import OMAStatements.S_oeis_a340347

/-!
# Proof of OEIS A340347 Surjectivity

Every lexicographically earliest valid sequence takes every positive integer value.
The proof maintains the invariant that the sown digit prefix has length at most that of the
sequence itself, and constructs a strictly lexicographically smaller valid sequence whenever a
positive integer is omitted.
-/

namespace OMA.S_oeis_a340347.Proof

open OMA.S_oeis_a340347

/-- Decimal digits of a natural number, most significant digit first. -/
private def digitsMsf (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

/-- Natural number represented by a most-significant-first list of decimal digits. -/
private def ofDigitsMsf (ds : List ℕ) : ℕ :=
  Nat.ofDigits 10 ds.reverse

/-- A non-empty list of base-10 digits with a nonzero leading digit. -/
private def ValidDigits (ds : List ℕ) : Prop :=
  ds ≠ [] ∧ (∀ d ∈ ds, d < 10) ∧ ds.getD 0 0 ≠ 0

/-- Repeat a digit block `t` times. -/
private def repeatList (R : List ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => R ++ repeatList R t

private lemma getD_append_left {ds₁ ds₂ : List ℕ} {i d : ℕ} (hi : i < ds₁.length) :
    (ds₁ ++ ds₂).getD i d = ds₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {ds₁ ds₂ : List ℕ} {i d : ℕ} (hi : ds₁.length ≤ i) :
    (ds₁ ++ ds₂).getD i d = ds₂.getD (i - ds₁.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma digitsMsf_valid {n : ℕ} (hn : 0 < n) : ValidDigits (digitsMsf n) := by
  have hne : Nat.digits 10 n ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  have hrev_ne : digitsMsf n ≠ [] := by
    simpa [digitsMsf] using hne
  have hlt : ∀ d ∈ digitsMsf n, d < 10 := by
    intro d hd
    simp only [digitsMsf, List.mem_reverse] at hd
    exact Nat.digits_lt_base (by norm_num) hd
  have hlast : (Nat.digits 10 n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hn)
  have hhead : (digitsMsf n).getD 0 0 ≠ 0 := by
    cases hrev : (Nat.digits 10 n).reverse with
    | nil => exact absurd hrev hrev_ne
    | cons a l =>
      have hlast_eq : (Nat.digits 10 n).getLast hne = a := by
        have h1 : (Nat.digits 10 n).reverse.head (by simp [hrev]) = a := by simp [hrev]
        rw [List.head_reverse] at h1
        exact h1
      simpa [digitsMsf, hrev, hlast_eq] using hlast
  exact ⟨hrev_ne, hlt, hhead⟩

private lemma ofDigitsMsf_digitsMsf (n : ℕ) : ofDigitsMsf (digitsMsf n) = n := by
  simp [ofDigitsMsf, digitsMsf, Nat.ofDigits_digits]

private lemma digitsMsf_ofDigitsMsf {ds : List ℕ} (h : ValidDigits ds) :
    digitsMsf (ofDigitsMsf ds) = ds := by
  obtain ⟨hne, hlt, hhead⟩ := h
  have hrev_ne : ds.reverse ≠ [] := by simpa using hne
  have hlt_rev : ∀ d ∈ ds.reverse, d < 10 := by
    intro d hd
    exact hlt d (List.mem_reverse.mp hd)
  have hlast : ∀ h' : ds.reverse ≠ [], ds.reverse.getLast h' ≠ 0 := by
    intro h'
    rcases List.exists_cons_of_ne_nil hne with ⟨a, l, rfl⟩
    have hget : (a :: l).reverse.getLast h' = a := by
      simp
    rw [hget]
    simpa using hhead
  have hdig : Nat.digits 10 (Nat.ofDigits 10 ds.reverse) = ds.reverse :=
    Nat.digits_ofDigits 10 (by norm_num) ds.reverse hlt_rev hlast
  simp [digitsMsf, ofDigitsMsf, hdig]

private lemma ofDigitsMsf_append (ds₁ ds₂ : List ℕ) :
    ofDigitsMsf (ds₁ ++ ds₂) = ofDigitsMsf ds₁ * 10 ^ ds₂.length + ofDigitsMsf ds₂ := by
  simp only [ofDigitsMsf, List.reverse_append, Nat.ofDigits_append, List.length_reverse]
  ring

private lemma ofDigitsMsf_lt_pow {ds : List ℕ} (h : ∀ d ∈ ds, d < 10) :
    ofDigitsMsf ds < 10 ^ ds.length := by
  have hrev : ∀ d ∈ ds.reverse, d < 10 := fun d hd => h d (List.mem_reverse.mp hd)
  simpa [ofDigitsMsf, List.length_reverse] using
    Nat.ofDigits_lt_base_pow_length (b := 10) (by norm_num) hrev

private lemma ofDigitsMsf_ge_pow {ds : List ℕ} (h : ValidDigits ds) :
    10 ^ (ds.length - 1) ≤ ofDigitsMsf ds := by
  obtain ⟨hne, _, hhead⟩ := h
  cases hds : ds with
  | nil => exact absurd hds hne
  | cons a l =>
    have ha : 1 ≤ a := by
      have ha0 : a ≠ 0 := by simpa [hds] using hhead
      omega
    have hcalc : ofDigitsMsf (a :: l) = a * 10 ^ l.length + ofDigitsMsf l := by
      have h1 := ofDigitsMsf_append [a] l
      simpa [ofDigitsMsf, Nat.ofDigits_singleton] using h1
    rw [hcalc]
    simp only [List.length_cons, Nat.add_sub_cancel]
    calc
      10 ^ l.length = 1 * 10 ^ l.length := by ring
      _ ≤ a * 10 ^ l.length := Nat.mul_le_mul_right _ ha
      _ ≤ a * 10 ^ l.length + ofDigitsMsf l := Nat.le_add_right _ _

private lemma ofDigitsMsf_replicate_zero (k : ℕ) :
    ofDigitsMsf (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [ofDigitsMsf]
  | succ k ih =>
    have h : List.replicate (k + 1) 0 = [0] ++ List.replicate k 0 := rfl
    rw [h, ofDigitsMsf_append, ih]
    simp [ofDigitsMsf]

private lemma ofDigitsMsf_replicate_nine (k : ℕ) :
    ofDigitsMsf (List.replicate k 9) + 1 = 10 ^ k := by
  induction k with
  | zero => simp [ofDigitsMsf]
  | succ k ih =>
    have h : List.replicate (k + 1) 9 = [9] ++ List.replicate k 9 := rfl
    rw [h, ofDigitsMsf_append]
    simp only [List.length_replicate]
    have h9 : ofDigitsMsf [9] = 9 := by simp [ofDigitsMsf]
    rw [h9]
    omega

private lemma digitsMsf_length_le_of_lt_pow {n k : ℕ} (hn : 0 < n) (h : n < 10 ^ k) :
    (digitsMsf n).length ≤ k := by
  by_contra hgt
  push Not at hgt
  have h1 : 10 ^ k ≤ 10 ^ ((digitsMsf n).length - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 10 ^ ((digitsMsf n).length - 1) ≤ ofDigitsMsf (digitsMsf n) :=
    ofDigitsMsf_ge_pow (digitsMsf_valid hn)
  rw [ofDigitsMsf_digitsMsf] at h2
  omega

private lemma digitsMsf_length_ge_of_pow_le {n k : ℕ} (h : 10 ^ k ≤ n) :
    k + 1 ≤ (digitsMsf n).length := by
  have hn : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) k) h
  have hlt : n < 10 ^ (digitsMsf n).length := by
    have h1 := ofDigitsMsf_lt_pow (digitsMsf_valid hn).2.1
    simpa [ofDigitsMsf_digitsMsf] using h1
  by_contra hle
  push Not at hle
  have hpow : 10 ^ (digitsMsf n).length ≤ 10 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma digitsMsf_length_succ_le {n : ℕ} (hn : 0 < n) :
    (digitsMsf (n + 1)).length ≤ (digitsMsf n).length + 1 := by
  have hlt : n < 10 ^ (digitsMsf n).length := by
    have h1 := ofDigitsMsf_lt_pow (digitsMsf_valid hn).2.1
    simpa [ofDigitsMsf_digitsMsf] using h1
  have hlt2 : n + 1 < 10 ^ ((digitsMsf n).length + 1) := by
    have hpow : 10 ^ (digitsMsf n).length + 1 ≤ 10 ^ ((digitsMsf n).length + 1) := by
      have : 10 ^ (digitsMsf n).length * 10 = 10 ^ ((digitsMsf n).length + 1) := by
        rw [pow_succ]
      have hpos : 0 < 10 ^ (digitsMsf n).length := pow_pos (by norm_num) _
      omega
    omega
  exact digitsMsf_length_le_of_lt_pow (Nat.succ_pos n) hlt2

private lemma digitsMsf_succ_length_eq_of_head_eq {n : ℕ} (hn : 0 < n)
    (hhead : (digitsMsf n).getD 0 0 = (digitsMsf (n + 1)).getD 0 0) :
    (digitsMsf (n + 1)).length = (digitsMsf n).length := by
  set L := (digitsMsf n).length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil (digitsMsf_valid hn).1
  have hlt : n < 10 ^ L := by
    have h1 := ofDigitsMsf_lt_pow (digitsMsf_valid hn).2.1
    simpa [ofDigitsMsf_digitsMsf, L] using h1
  by_cases hlt1 : n + 1 < 10 ^ L
  · have hle : (digitsMsf (n + 1)).length ≤ L :=
      digitsMsf_length_le_of_lt_pow (Nat.succ_pos n) hlt1
    have hge : L ≤ (digitsMsf (n + 1)).length := by
      have hpow : 10 ^ (L - 1) ≤ n := by
        have h1 := ofDigitsMsf_ge_pow (digitsMsf_valid hn)
        simpa [ofDigitsMsf_digitsMsf, L] using h1
      have h2 := digitsMsf_length_ge_of_pow_le (n := n + 1) (le_trans hpow (Nat.le_succ n))
      omega
    omega
  · have heq : n + 1 = 10 ^ L := by omega
    have h10 : digitsMsf (n + 1) = 1 :: List.replicate L 0 := by
      have hv : ValidDigits (1 :: List.replicate L 0) := by
        refine ⟨by simp, ?_, by simp⟩
        intro d hd
        simp only [List.mem_cons, List.mem_replicate] at hd
        rcases hd with rfl | ⟨_, rfl⟩ <;> norm_num
      have hval : ofDigitsMsf (1 :: List.replicate L 0) = n + 1 := by
        have h1 : 1 :: List.replicate L 0 = [1] ++ List.replicate L 0 := rfl
        rw [h1, ofDigitsMsf_append, ofDigitsMsf_replicate_zero]
        simp [ofDigitsMsf, heq]
      simpa [hval] using digitsMsf_ofDigitsMsf hv
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL_pos)
    have hn9 : digitsMsf n = List.replicate L 9 := by
      have hv : ValidDigits (List.replicate L 9) := by
        refine ⟨?_, ?_, ?_⟩
        · simp [Nat.ne_of_gt hL_pos]
        · intro d hd
          simp only [List.mem_replicate] at hd
          rcases hd with ⟨_, rfl⟩
          norm_num
        · simp [hk]
      have hval : ofDigitsMsf (List.replicate L 9) = n := by
        have h9 := ofDigitsMsf_replicate_nine L
        omega
      simpa [hval] using digitsMsf_ofDigitsMsf hv
    rw [hn9, h10, hk] at hhead
    simp at hhead

private lemma repeatList_append_comm (R : List ℕ) (t : ℕ) :
    R ++ repeatList R t = repeatList R t ++ R := by
  induction t with
  | zero => simp [repeatList]
  | succ t ih =>
    simp only [repeatList]
    calc
      R ++ (R ++ repeatList R t) = R ++ (repeatList R t ++ R) := by rw [ih]
      _ = (R ++ repeatList R t) ++ R := by rw [List.append_assoc]

private lemma repeatList_length (R : List ℕ) (t : ℕ) :
    (repeatList R t).length = t * R.length := by
  induction t with
  | zero => simp [repeatList]
  | succ t ih =>
    simp only [repeatList, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma validDigits_append {ds₁ ds₂ : List ℕ}
    (h₁ : ValidDigits ds₁) (h₂ : ∀ d ∈ ds₂, d < 10) :
    ValidDigits (ds₁ ++ ds₂) := by
  refine ⟨by simp [h₁.1], ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd₁ | hd₂
    · exact h₁.2.1 d hd₁
    · exact h₂ d hd₂
  · rw [getD_append_left (List.length_pos_of_ne_nil h₁.1)]
    exact h₁.2.2

private lemma repeatList_valid {R : List ℕ} (hR : ValidDigits R) :
    ∀ {t : ℕ}, 0 < t → ValidDigits (repeatList R t)
  | 0, ht => by omega
  | 1, _ => by simpa [repeatList] using hR
  | t + 2, _ => by
    have ih : ValidDigits (repeatList R (t + 1)) :=
      repeatList_valid hR (Nat.succ_pos t)
    have hlt : ∀ d ∈ repeatList R (t + 1), d < 10 := ih.2.1
    simpa [repeatList] using validDigits_append hR hlt

/-- Given a valid digit buffer `R` and bound `B`, returns `(x, R')` with `B < x`, `ValidDigits R'`,
and `R ++ digitsMsf x = digitsMsf (x + 1) ++ R'`. -/
private def nextNonPit (R : List ℕ) (B : ℕ) : ℕ × List ℕ :=
  let L := R.length
  let r := ofDigitsMsf R
  let P := repeatList R (B + 1)
  if 10 ^ (L - 1) < r then
    let R' := digitsMsf (r - 1)
    (ofDigitsMsf (P ++ R'), R')
  else
    let R' := List.replicate L 9
    (ofDigitsMsf (P ++ (0 :: R')), R')

private lemma nextNonPit_spec {R : List ℕ} (hR : ValidDigits R) (B : ℕ) :
    let res := nextNonPit R B
    B < res.1 ∧ ValidDigits res.2 ∧ R ++ digitsMsf res.1 = digitsMsf (res.1 + 1) ++ res.2 := by
  dsimp only [nextNonPit]
  set L := R.length
  set r := ofDigitsMsf R
  set P := repeatList R (B + 1)
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hR.1
  have hr_ge : 10 ^ (L - 1) ≤ r := ofDigitsMsf_ge_pow hR
  have hr_lt : r < 10 ^ L := ofDigitsMsf_lt_pow hR.2.1
  have hP_valid : ValidDigits P := repeatList_valid hR (Nat.succ_pos B)
  have hP_len : P.length = (B + 1) * L := repeatList_length R (B + 1)
  have hB_lt_pow : B < 10 ^ B := Nat.lt_pow_self (by norm_num : 1 < 10)
  have hB_le_P : B ≤ P.length - 1 := by
    have h1 : B + 1 ≤ (B + 1) * L := Nat.le_mul_of_pos_right (B + 1) hL_pos
    omega
  by_cases hgt : 10 ^ (L - 1) < r
  · simp only [hgt, ↓reduceIte]
    set R' := digitsMsf (r - 1)
    have hr1_pos : 0 < r - 1 :=
      lt_of_lt_of_le (pow_pos (by norm_num : 0 < 10) (L - 1)) (by omega)
    have hR'_valid : ValidDigits R' := digitsMsf_valid hr1_pos
    have hR'_len : R'.length = L := by
      have hle : R'.length ≤ L := digitsMsf_length_le_of_lt_pow hr1_pos (by omega)
      have hge : L ≤ R'.length := by
        have h2 := digitsMsf_length_ge_of_pow_le (n := r - 1) (k := L - 1) (by omega)
        dsimp only [R'] at h2 ⊢
        omega
      omega
    have hR'_val : ofDigitsMsf R' = r - 1 := ofDigitsMsf_digitsMsf (r - 1)
    have hPR'_valid : ValidDigits (P ++ R') := validDigits_append hP_valid hR'_valid.2.1
    have hPR_valid : ValidDigits (P ++ R) := validDigits_append hP_valid hR.2.1
    have hx_digits : digitsMsf (ofDigitsMsf (P ++ R')) = P ++ R' := digitsMsf_ofDigitsMsf hPR'_valid
    have hx_gt : B < ofDigitsMsf (P ++ R') := by
      have h1 : 10 ^ B ≤ 10 ^ ((P ++ R').length - 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        simp only [List.length_append]
        omega
      exact lt_of_lt_of_le hB_lt_pow (le_trans h1 (ofDigitsMsf_ge_pow hPR'_valid))
    have hx1_val : ofDigitsMsf (P ++ R') + 1 = ofDigitsMsf (P ++ R) := by
      rw [ofDigitsMsf_append, ofDigitsMsf_append, hR'_len, hR'_val]
      change ofDigitsMsf P * 10 ^ L + (r - 1) + 1 = ofDigitsMsf P * 10 ^ L + r
      omega
    have hx1_digits : digitsMsf (ofDigitsMsf (P ++ R') + 1) = P ++ R := by
      rw [hx1_val]
      exact digitsMsf_ofDigitsMsf hPR_valid
    refine ⟨hx_gt, hR'_valid, ?_⟩
    rw [hx_digits, hx1_digits]
    have hcomm : R ++ P = P ++ R := repeatList_append_comm R (B + 1)
    calc
      R ++ (P ++ R') = (R ++ P) ++ R' := by rw [List.append_assoc]
      _ = (P ++ R) ++ R' := by rw [hcomm]
  · simp only [hgt, ↓reduceIte]
    set R' := List.replicate L 9
    have hR'_valid : ValidDigits R' := by
      refine ⟨?_, ?_, ?_⟩
      · simp [R', Nat.ne_of_gt hL_pos]
      · intro d hd
        simp only [R', List.mem_replicate] at hd
        rcases hd with ⟨_, rfl⟩
        norm_num
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL_pos)
        simp [R', hk]
    have h0R'_lt : ∀ d ∈ 0 :: R', d < 10 := by
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd'
      · norm_num
      · exact hR'_valid.2.1 d hd'
    have hP0R'_valid : ValidDigits (P ++ (0 :: R')) := validDigits_append hP_valid h0R'_lt
    have hPR0_valid : ValidDigits ((P ++ R) ++ [0]) := by
      have hPR_valid : ValidDigits (P ++ R) := validDigits_append hP_valid hR.2.1
      exact validDigits_append hPR_valid (by intro d hd; simp only [List.mem_singleton] at hd; subst hd; norm_num)
    have hx_digits : digitsMsf (ofDigitsMsf (P ++ (0 :: R'))) = P ++ (0 :: R') :=
      digitsMsf_ofDigitsMsf hP0R'_valid
    have hx_gt : B < ofDigitsMsf (P ++ (0 :: R')) := by
      have h1 : 10 ^ B ≤ 10 ^ ((P ++ (0 :: R')).length - 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        simp only [List.length_append, List.length_cons]
        omega
      exact lt_of_lt_of_le hB_lt_pow (le_trans h1 (ofDigitsMsf_ge_pow hP0R'_valid))
    have h0R'_val : ofDigitsMsf (0 :: R') + 1 = 10 ^ L := by
      have h1 : 0 :: R' = [0] ++ R' := rfl
      rw [h1, ofDigitsMsf_append]
      have h0 : ofDigitsMsf [0] = 0 := by simp [ofDigitsMsf]
      rw [h0, zero_mul, zero_add]
      simpa [R'] using ofDigitsMsf_replicate_nine L
    have hr_eq : r = 10 ^ (L - 1) := by omega
    have hpowL : 10 ^ (L - 1) * 10 = 10 ^ L := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL_pos)
      rw [hk, Nat.succ_sub_one, pow_succ]
    have hx1_val : ofDigitsMsf (P ++ (0 :: R')) + 1 = ofDigitsMsf ((P ++ R) ++ [0]) := by
      have hlen0R' : (0 :: R').length = L + 1 := by simp [R']
      have h1 : ofDigitsMsf (P ++ (0 :: R')) + 1 = ofDigitsMsf P * 10 ^ (L + 1) + 10 ^ L := by
        rw [ofDigitsMsf_append, hlen0R']
        omega
      have h2 : ofDigitsMsf ((P ++ R) ++ [0]) = (ofDigitsMsf P * 10 ^ L + r) * 10 := by
        rw [ofDigitsMsf_append, ofDigitsMsf_append]
        have h0 : ofDigitsMsf [0] = 0 := by simp [ofDigitsMsf]
        simp [h0, L, r]
      rw [h1, h2, hr_eq, pow_succ]
      nlinarith [hpowL]
    have hx1_digits : digitsMsf (ofDigitsMsf (P ++ (0 :: R')) + 1) = (P ++ R) ++ [0] := by
      rw [hx1_val]
      exact digitsMsf_ofDigitsMsf hPR0_valid
    refine ⟨hx_gt, hR'_valid, ?_⟩
    rw [hx_digits, hx1_digits]
    have hcomm : R ++ P = P ++ R := repeatList_append_comm R (B + 1)
    have h0R' : 0 :: R' = [0] ++ R' := rfl
    rw [h0R']
    simp only [← List.append_assoc, hcomm]

/-- Predicate characterizing non-pit indices of `a`. -/
private def isNonPit (a : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ k, pit a k ≠ i

/-- Number of non-pit indices strictly below `N`. -/
private noncomputable def nonPitCount (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  @Nat.count (isNonPit a) (Classical.decPred _) N

private lemma pit_strictMono {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) : StrictMono (pit a) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  have hk := ha (pit a k)
  simp only [pit]
  omega

private lemma isNonPit_pit_add_one {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (k : ℕ) :
    isNonPit a (pit a k + 1) := by
  intro j hjk
  have hmono := pit_strictMono ha
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have : pit a j < pit a k := hmono hlt
    omega
  · omega
  · have hle : pit a (k + 1) ≤ pit a j := hmono.monotone hgt
    have hk_pos : 0 < a (pit a k) := ha (pit a k)
    simp only [pit] at hle
    omega

private lemma isNonPit_infinite {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) :
    {i | isNonPit a i}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k => pit a k + 1) ?_ ?_
  · intro j k hjk
    dsimp only at hjk
    exact (pit_strictMono ha).injective (by omega)
  · intro k
    exact isNonPit_pit_add_one ha k

private lemma nonPitCount_zero (a : ℕ → ℕ) : nonPitCount a 0 = 0 := by
  simp [nonPitCount, Nat.count_zero]

private lemma nonPitCount_succ_of_isNonPit {a : ℕ → ℕ} {N : ℕ} (h : isNonPit a N) :
    nonPitCount a (N + 1) = nonPitCount a N + 1 := by
  let _ := Classical.decPred (isNonPit a)
  change Nat.count (isNonPit a) (N + 1) = Nat.count (isNonPit a) N + 1
  rw [Nat.count_succ, if_pos h]

private lemma nonPitCount_succ_of_not_isNonPit {a : ℕ → ℕ} {N : ℕ} (h : ¬ isNonPit a N) :
    nonPitCount a (N + 1) = nonPitCount a N := by
  let _ := Classical.decPred (isNonPit a)
  change Nat.count (isNonPit a) (N + 1) = Nat.count (isNonPit a) N
  simp [Nat.count_succ, h]

private lemma nonPitCount_mono (a : ℕ → ℕ) : Monotone (nonPitCount a) := by
  let _ := Classical.decPred (isNonPit a)
  exact Nat.count_monotone (isNonPit a)

private lemma sown_pos (a : ℕ → ℕ) (n : ℕ) : 0 < sown a n := by
  simp [sown]

private lemma sown_nonPitCount {a : ℕ → ℕ} {N : ℕ} (h : isNonPit a N) :
    sown a (nonPitCount a N) = a N + 1 := by
  let _ := Classical.decPred (isNonPit a)
  change a (Nat.nth (isNonPit a) (Nat.count (isNonPit a) N)) + 1 = a N + 1
  rw [Nat.nth_count h]

private lemma nonPitCount_nth_add_one {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (k : ℕ) :
    nonPitCount a (Nat.nth (isNonPit a) k + 1) = k + 1 := by
  let _ := Classical.decPred (isNonPit a)
  have hmem : isNonPit a (Nat.nth (isNonPit a) k) :=
    Nat.nth_mem_of_infinite (isNonPit_infinite ha) k
  rw [nonPitCount_succ_of_isNonPit hmem]
  change Nat.count (isNonPit a) (Nat.nth (isNonPit a) k) + 1 = k + 1
  rw [Nat.count_nth_of_infinite (isNonPit_infinite ha) k]

private lemma digitList_zero (f : ℕ → ℕ) : digitList f 0 = [] := by
  simp [digitList]

private lemma digitList_succ (f : ℕ → ℕ) (N : ℕ) :
    digitList f (N + 1) = digitList f N ++ digitsMsf (f N) := by
  simp [digitList, List.range_succ, List.flatMap_append, digitsMsf]

private lemma digitList_lt_ten {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) (N : ℕ) :
    ∀ d ∈ digitList f N, d < 10 := by
  induction N with
  | zero => simp [digitList_zero]
  | succ N ih =>
    intro d hd
    rw [digitList_succ, List.mem_append] at hd
    rcases hd with h1 | h2
    · exact ih d h1
    · exact (digitsMsf_valid (hf N)).2.1 d h2

private lemma digitList_length_ge {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) :
    ∀ N, N ≤ (digitList f N).length
  | 0 => by simp [digitList_zero]
  | N + 1 => by
    have ih := digitList_length_ge hf N
    have hpos : 0 < (digitsMsf (f N)).length :=
      List.length_pos_of_ne_nil (digitsMsf_valid (hf N)).1
    rw [digitList_succ, List.length_append]
    omega

private lemma digitList_prefix_of_le (f : ℕ → ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ∃ suf, digitList f N₂ = digitList f N₁ ++ suf := by
  induction N₂ with
  | zero =>
    have h0 : N₁ = 0 := by omega
    subst h0
    exact ⟨[], by simp⟩
  | succ N₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact ⟨[], by simp⟩
    · obtain ⟨suf, hsuf⟩ := ih (Nat.lt_succ_iff.mp hlt)
      exact ⟨suf ++ digitsMsf (f N₂), by rw [digitList_succ, hsuf, List.append_assoc]⟩

private lemma digitList_getD_eq_digitAt {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) {k N : ℕ}
    (hk : k < (digitList f N).length) :
    (digitList f N).getD k 0 = digitAt f k := by
  simp only [digitAt]
  have hle_N : N ≤ (digitList f N).length := digitList_length_ge hf N
  by_cases h : N ≤ k + 1
  · obtain ⟨suf, hsuf⟩ := digitList_prefix_of_le f h
    rw [hsuf, getD_append_left hk]
  · have hle : k + 1 ≤ N := by omega
    have hk_len : k < (digitList f (k + 1)).length := by
      have := digitList_length_ge hf (k + 1)
      omega
    obtain ⟨suf, hsuf⟩ := digitList_prefix_of_le f hle
    rw [hsuf, getD_append_left hk_len]

private lemma digitAt_eq_head_of_length_eq {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) (N : ℕ) :
    digitAt f (digitList f N).length = (digitsMsf (f N)).getD 0 0 := by
  set k := (digitList f N).length
  have hk_lt : k < (digitList f (N + 1)).length := by
    have hpos : 0 < (digitsMsf (f N)).length :=
      List.length_pos_of_ne_nil (digitsMsf_valid (hf N)).1
    rw [digitList_succ, List.length_append]
    omega
  rw [← digitList_getD_eq_digitAt hf hk_lt, digitList_succ, getD_append_right (le_refl k)]
  simp [k]

private lemma digitList_prefix_of_digitAt_eq {f g : ℕ → ℕ} (hf : ∀ n, 0 < f n)
    (hg : ∀ n, 0 < g n) (hdig : ∀ k, digitAt f k = digitAt g k) {N M : ℕ}
    (hlen : (digitList g M).length ≤ (digitList f N).length) :
    ∃ R, digitList f N = digitList g M ++ R := by
  refine ⟨(digitList f N).drop (digitList g M).length, ?_⟩
  refine List.ext_getElem ?_ ?_
  · simp [hlen]
  · intro i hi₁ hi₂
    have hi_f : i < (digitList f N).length := hi₁
    by_cases him : i < (digitList g M).length
    · have hget_r :
          (digitList g M ++ (digitList f N).drop (digitList g M).length)[i] =
            (digitList g M)[i] :=
        List.getElem_append_left him
      rw [hget_r]
      have h1 : (digitList f N)[i] = (digitList f N).getD i 0 :=
        (List.getD_eq_getElem (digitList f N) 0 hi_f).symm
      have h2 : (digitList g M)[i] = (digitList g M).getD i 0 :=
        (List.getD_eq_getElem (digitList g M) 0 him).symm
      rw [h1, h2, digitList_getD_eq_digitAt hf hi_f, digitList_getD_eq_digitAt hg him, hdig]
    · have him_le : (digitList g M).length ≤ i := by omega
      rw [List.getElem_append_right him_le, List.getElem_drop]
      congr 1
      omega

private lemma pit_lt_succ (a : ℕ → ℕ) (k : ℕ) : pit a k < pit a (k + 1) := by
  simp only [pit]
  omega

private lemma pit_mono (a : ℕ → ℕ) : Monotone (pit a) := by
  intro j k hjk
  induction hjk with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (pit_lt_succ a _))

private lemma pit_eq_of_le {a c : ℕ → ℕ} {K : ℕ}
    (hagree : ∀ i < pit a K, c i = a i) :
    ∀ {k : ℕ}, k ≤ K → pit c k = pit a k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_le : k ≤ K := by omega
    have ih : pit c k = pit a k := pit_eq_of_le hagree hk_le
    have hlt : pit a k < pit a K :=
      lt_of_lt_of_le (pit_lt_succ a k) (pit_mono a hk)
    simp only [pit, ih, hagree (pit a k) hlt]

private lemma isNonPit_iff_of_lt {a c : ℕ → ℕ} {K : ℕ}
    (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c n)
    (hagree : ∀ i < pit a K, c i = a i) {i : ℕ} (hi : i < pit a K) :
    isNonPit c i ↔ isNonPit a i := by
  constructor
  · intro hci k hki
    by_cases hk : k ≤ K
    · exact hci k (by rw [pit_eq_of_le hagree hk]; exact hki)
    · have hle : pit a K ≤ pit a k := (pit_strictMono ha).monotone (by omega)
      omega
  · intro hai k hki
    by_cases hk : k ≤ K
    · exact hai k (by rw [← pit_eq_of_le hagree hk]; exact hki)
    · have hle : pit c K ≤ pit c k := (pit_strictMono hc).monotone (by omega)
      rw [pit_eq_of_le hagree (le_refl K)] at hle
      omega

private lemma nonPitCount_eq_of_le {a c : ℕ → ℕ} {K : ℕ}
    (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c n)
    (hagree : ∀ i < pit a K, c i = a i) :
    ∀ {N : ℕ}, N ≤ pit a K → nonPitCount c N = nonPitCount a N
  | 0, _ => by simp [nonPitCount_zero]
  | N + 1, hN => by
    have ih := nonPitCount_eq_of_le ha hc hagree (by omega : N ≤ pit a K)
    have hiff := isNonPit_iff_of_lt ha hc hagree (by omega : N < pit a K)
    by_cases h : isNonPit a N
    · rw [nonPitCount_succ_of_isNonPit (hiff.mpr h), nonPitCount_succ_of_isNonPit h, ih]
    · rw [nonPitCount_succ_of_not_isNonPit (fun hcN => h (hiff.mp hcN)),
        nonPitCount_succ_of_not_isNonPit h, ih]

private lemma nth_isNonPit_lt_of_lt_count {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {N j : ℕ}
    (hj : j < nonPitCount a N) : Nat.nth (isNonPit a) j < N := by
  let _ := Classical.decPred (isNonPit a)
  by_contra hge
  push Not at hge
  have hle : j + 1 ≤ Nat.count (isNonPit a) (Nat.nth (isNonPit a) j + 1) := by
    change j + 1 ≤ nonPitCount a (Nat.nth (isNonPit a) j + 1)
    rw [nonPitCount_nth_add_one ha j]
  have hle2 : Nat.count (isNonPit a) (Nat.nth (isNonPit a) j) = j :=
    Nat.count_nth_of_infinite (isNonPit_infinite ha) j
  have hle3 : Nat.count (isNonPit a) N ≤ Nat.count (isNonPit a) (Nat.nth (isNonPit a) j) :=
    Nat.count_monotone (isNonPit a) hge
  change j < Nat.count (isNonPit a) N at hj
  omega

private lemma sown_eq_of_lt_count {a c : ℕ → ℕ} {K : ℕ}
    (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c n)
    (hagree : ∀ i < pit a K, c i = a i) {j : ℕ}
    (hj : j < nonPitCount a (pit a K)) : sown c j = sown a j := by
  have hi_lt : Nat.nth (isNonPit a) j < pit a K :=
    nth_isNonPit_lt_of_lt_count ha hj
  have hnth_eq : Nat.nth (isNonPit c) j = Nat.nth (isNonPit a) j := by
    let _ := Classical.decPred (isNonPit a)
    let _ := Classical.decPred (isNonPit c)
    have hmem_a : isNonPit a (Nat.nth (isNonPit a) j) :=
      Nat.nth_mem_of_infinite (isNonPit_infinite ha) j
    have hmem_c : isNonPit c (Nat.nth (isNonPit a) j) :=
      (isNonPit_iff_of_lt ha hc hagree hi_lt).mpr hmem_a
    have hcount_c : Nat.count (isNonPit c) (Nat.nth (isNonPit a) j) = j := by
      change nonPitCount c (Nat.nth (isNonPit a) j) = j
      rw [nonPitCount_eq_of_le ha hc hagree (le_of_lt hi_lt)]
      exact Nat.count_nth_of_infinite (isNonPit_infinite ha) j
    have hnth_c := Nat.nth_count hmem_c
    rw [hcount_c] at hnth_c
    exact hnth_c
  change c (Nat.nth (isNonPit c) j) + 1 = a (Nat.nth (isNonPit a) j) + 1
  rw [hnth_eq, hagree _ hi_lt]

private lemma digitList_eq_of_eq_lt {f g : ℕ → ℕ} :
    ∀ {N : ℕ}, (∀ i < N, f i = g i) → digitList f N = digitList g N
  | 0, _ => by simp [digitList_zero]
  | N + 1, h => by
    have ih := digitList_eq_of_eq_lt (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [digitList_succ, digitList_succ, ih, h N (Nat.lt_succ_self N)]

private lemma sown_digitList_length_le {a : ℕ → ℕ} (ha : Valid a) :
    ∀ N : ℕ, (digitList (sown a) (nonPitCount a N)).length ≤ (digitList a N).length
  | 0 => by simp [nonPitCount_zero, digitList_zero]
  | N + 1 => by
    have ih := sown_digitList_length_le ha N
    by_cases hnp : isNonPit a N
    · rw [nonPitCount_succ_of_isNonPit hnp, digitList_succ, digitList_succ,
        List.length_append, List.length_append, sown_nonPitCount hnp]
      rcases lt_or_eq_of_le ih with hlt | heq
      · have hlen := digitsMsf_length_succ_le (ha.1 N)
        omega
      · have hhead_a : digitAt a (digitList a N).length = (digitsMsf (a N)).getD 0 0 :=
          digitAt_eq_head_of_length_eq ha.1 N
        have hhead_b :
            digitAt (sown a) (digitList (sown a) (nonPitCount a N)).length =
              (digitsMsf (a N + 1)).getD 0 0 := by
          simpa [sown_nonPitCount hnp] using digitAt_eq_head_of_length_eq (sown_pos a) (nonPitCount a N)
        have hhead_eq : (digitsMsf (a N)).getD 0 0 = (digitsMsf (a N + 1)).getD 0 0 := by
          rw [← hhead_a, ← hhead_b, heq, ha.2.2]
        have hlen := digitsMsf_succ_length_eq_of_head_eq (ha.1 N) hhead_eq
        omega
    · rw [nonPitCount_succ_of_not_isNonPit hnp, digitList_succ, List.length_append]
      omega

private lemma exists_pit_gt {a : ℕ → ℕ} (ha : Valid a) (m : ℕ) :
    ∃ K, m < a (pit a K) := by
  by_contra hle
  push Not at hle
  have hinj : Set.InjOn (fun k => a (pit a k)) (Finset.range (m + 2) : Set ℕ) := by
    intro x _ y _ hxy
    exact (pit_strictMono ha.1).injective (ha.2.1 hxy)
  have himage : (Finset.range (m + 2)).image (fun k => a (pit a k)) ⊆ Finset.range (m + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle k))
  have hcard1 : ((Finset.range (m + 2)).image (fun k => a (pit a k))).card = m + 2 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard2 := Finset.card_le_card himage
  rw [hcard1, Finset.card_range] at hcard2
  omega

private lemma initial_buffer {a : ℕ → ℕ} (ha : Valid a) (p : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ R, ValidDigits R ∧
      digitList a p ++ digitsMsf m = digitList (sown a) (nonPitCount a p) ++ R := by
  have hlen : (digitList (sown a) (nonPitCount a p)).length ≤ (digitList a p).length :=
    sown_digitList_length_le ha p
  obtain ⟨R₀, hR₀⟩ := digitList_prefix_of_digitAt_eq ha.1 (sown_pos a) ha.2.2 hlen
  refine ⟨R₀ ++ digitsMsf m, ?_, ?_⟩
  · have hm_valid : ValidDigits (digitsMsf m) := digitsMsf_valid hm
    have hne : R₀ ++ digitsMsf m ≠ [] := by simp [hm_valid.1]
    have hlt : ∀ d ∈ R₀ ++ digitsMsf m, d < 10 := by
      intro d hd
      rcases List.mem_append.mp hd with hd₀ | hdm
      · have hd_a : d ∈ digitList a p := by rw [hR₀]; exact List.mem_append_right _ hd₀
        exact digitList_lt_ten ha.1 p d hd_a
      · exact hm_valid.2.1 d hdm
    have hhead : (R₀ ++ digitsMsf m).getD 0 0 ≠ 0 := by
      cases hR₀_eq : R₀ with
      | nil =>
        simpa using hm_valid.2.2
      | cons d rest =>
        rw [getD_append_left (by simp)]
        have hpos_len : (digitList (sown a) (nonPitCount a p)).length < (digitList a p).length := by
          rw [hR₀, hR₀_eq, List.length_append]
          simp
        have hget_a :
            (digitList a p).getD (digitList (sown a) (nonPitCount a p)).length 0 = d := by
          rw [hR₀, hR₀_eq, getD_append_right (le_refl _)]
          simp
        have hdig_a :
            digitAt a (digitList (sown a) (nonPitCount a p)).length = d := by
          rw [← digitList_getD_eq_digitAt ha.1 hpos_len, hget_a]
        have hdig_b :
            digitAt (sown a) (digitList (sown a) (nonPitCount a p)).length =
              (digitsMsf (sown a (nonPitCount a p))).getD 0 0 :=
          digitAt_eq_head_of_length_eq (sown_pos a) (nonPitCount a p)
        have hd_eq : (digitsMsf (sown a (nonPitCount a p))).getD 0 0 = d := by
          rw [← hdig_b, ← ha.2.2, hdig_a]
        have hd_ne : d ≠ 0 := by
          rw [← hd_eq]
          exact (digitsMsf_valid (sown_pos a (nonPitCount a p))).2.2
        simpa using hd_ne
    exact ⟨hne, hlt, hhead⟩
  · rw [hR₀, List.append_assoc]

/-- State for extending a modified prefix into a valid strictly increasing tail. -/
private structure ExtState where
  rem : ℕ
  bound : ℕ
  buf : List ℕ

/-- One step of the extension state machine. -/
private def stepState (st : ExtState) : ℕ × ExtState :=
  match st.rem with
  | 0 =>
    let x := st.bound + 1
    (x, ⟨x, x, st.buf ++ digitsMsf x⟩)
  | _ + 1 =>
    let res := nextNonPit st.buf st.bound
    (res.1, ⟨st.rem - 1, res.1, res.2⟩)

private def stateAt (init : ExtState) : ℕ → ExtState
  | 0 => init
  | s + 1 => (stepState (stateAt init s)).2

private def valAt (init : ExtState) (s : ℕ) : ℕ :=
  (stepState (stateAt init s)).1

private lemma stateAt_buf_valid {init : ExtState} (hinit : ValidDigits init.buf) :
    ∀ s, ValidDigits (stateAt init s).buf
  | 0 => hinit
  | s + 1 => by
    have ih := stateAt_buf_valid hinit s
    change ValidDigits (stepState (stateAt init s)).2.buf
    cases hrem : (stateAt init s).rem with
    | zero =>
      simp only [stepState, hrem]
      exact validDigits_append ih (digitsMsf_valid (Nat.succ_pos _)).2.1
    | succ r =>
      simp only [stepState, hrem]
      exact (nextNonPit_spec ih (stateAt init s).bound).2.1

private lemma stateAt_bound_lt_valAt {init : ExtState} (hinit : ValidDigits init.buf) (s : ℕ) :
    (stateAt init s).bound < valAt init s := by
  have hbuf := stateAt_buf_valid hinit s
  change (stateAt init s).bound < (stepState (stateAt init s)).1
  cases hrem : (stateAt init s).rem with
  | zero =>
    simp only [stepState, hrem]
    omega
  | succ r =>
    simp only [stepState, hrem]
    exact (nextNonPit_spec hbuf (stateAt init s).bound).1

private lemma stateAt_succ_bound (init : ExtState) (s : ℕ) :
    (stateAt init (s + 1)).bound = valAt init s := by
  change (stepState (stateAt init s)).2.bound = (stepState (stateAt init s)).1
  cases hrem : (stateAt init s).rem with
  | zero => simp [stepState, hrem]
  | succ r => simp [stepState, hrem]

private lemma stateAt_bound_strictMono {init : ExtState} (hinit : ValidDigits init.buf) :
    StrictMono (fun s => (stateAt init s).bound) := by
  refine strictMono_nat_of_lt_succ ?_
  intro s
  rw [stateAt_succ_bound]
  exact stateAt_bound_lt_valAt hinit s

private lemma valAt_strictMono {init : ExtState} (hinit : ValidDigits init.buf) :
    StrictMono (valAt init) := by
  intro s₁ s₂ hs
  have h1 : valAt init s₁ = (stateAt init (s₁ + 1)).bound := (stateAt_succ_bound init s₁).symm
  have h2 : (stateAt init (s₁ + 1)).bound ≤ (stateAt init s₂).bound :=
    (stateAt_bound_strictMono hinit).monotone hs
  exact lt_of_le_of_lt (by rw [h1]; exact h2) (stateAt_bound_lt_valAt hinit s₂)

private lemma init_bound_lt_valAt (init : ExtState) (hinit : ValidDigits init.buf) (s : ℕ) :
    init.bound < valAt init s := by
  have hle : init.bound ≤ (stateAt init s).bound :=
    (stateAt_bound_strictMono hinit).monotone (Nat.zero_le s)
  exact lt_of_le_of_lt hle (stateAt_bound_lt_valAt hinit s)

theorem surjectivity_proof : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  intro a ha_lex m hm
  by_contra hmiss
  push Not at hmiss
  obtain ⟨K, hK⟩ := exists_pit_gt ha_lex.1 m
  set p := pit a K
  obtain ⟨R, hR_valid, hR_eq⟩ := initial_buffer ha_lex.1 p hm
  set B₀ := max m ((Finset.range p).sup a)
  set init : ExtState := ⟨m, B₀, R⟩
  let c : ℕ → ℕ := fun n =>
    if n < p then a n else if n = p then m else valAt init (n - (p + 1))
  have hc_agree : ∀ i < p, c i = a i := fun i hi => if_pos hi
  have hc_p : c p = m := by simp [c]
  have hc_gt : ∀ s : ℕ, c (p + 1 + s) = valAt init s := by
    intro s
    have h1 : ¬ (p + 1 + s < p) := by omega
    have h2 : p + 1 + s ≠ p := by omega
    simp only [c, h1, ↓reduceIte, h2]
    congr 1
    omega
  have hm_le_B₀ : m ≤ B₀ := le_max_left _ _
  have ha_le_B₀ : ∀ i < p, a i ≤ B₀ := fun i hi =>
    le_trans (Finset.le_sup (f := a) (Finset.mem_range.mpr hi)) (le_max_right _ _)
  have hc_pos : ∀ n, 0 < c n := by
    intro n
    by_cases hlt : n < p
    · rw [hc_agree n hlt]; exact ha_lex.1.1 n
    · by_cases heq : n = p
      · subst heq; rw [hc_p]; exact hm
      · have hs : n = p + 1 + (n - (p + 1)) := by omega
        rw [hs, hc_gt]
        exact lt_of_le_of_lt (Nat.zero_le _) (init_bound_lt_valAt init hR_valid _)
  have hc_inj : Function.Injective c := by
    intro n₁ n₂ hn
    rcases lt_trichotomy n₁ p with h₁ | rfl | h₁ <;>
      rcases lt_trichotomy n₂ p with h₂ | rfl | h₂
    · rw [hc_agree n₁ h₁, hc_agree n₂ h₂] at hn
      exact ha_lex.1.2.1 hn
    · rw [hc_agree n₁ h₁, hc_p] at hn
      exact absurd hn (hmiss n₁)
    · have hs₂ : n₂ = p + 1 + (n₂ - (p + 1)) := by omega
      rw [hc_agree n₁ h₁, hs₂, hc_gt] at hn
      have hB : B₀ < valAt init (n₂ - (p + 1)) := init_bound_lt_valAt init hR_valid (n₂ - (p + 1))
      have hlt := lt_of_le_of_lt (ha_le_B₀ n₁ h₁) hB
      omega
    · rw [hc_p, hc_agree n₂ h₂] at hn
      exact absurd hn.symm (hmiss n₂)
    · rfl
    · have hs₂ : n₂ = p + 1 + (n₂ - (p + 1)) := by omega
      rw [hc_p, hs₂, hc_gt] at hn
      have hB : B₀ < valAt init (n₂ - (p + 1)) := init_bound_lt_valAt init hR_valid (n₂ - (p + 1))
      have hlt := lt_of_le_of_lt hm_le_B₀ hB
      omega
    · have hs₁ : n₁ = p + 1 + (n₁ - (p + 1)) := by omega
      rw [hs₁, hc_gt, hc_agree n₂ h₂] at hn
      have hB : B₀ < valAt init (n₁ - (p + 1)) := init_bound_lt_valAt init hR_valid (n₁ - (p + 1))
      have hlt := lt_of_le_of_lt (ha_le_B₀ n₂ h₂) hB
      omega
    · have hs₁ : n₁ = p + 1 + (n₁ - (p + 1)) := by omega
      rw [hs₁, hc_gt, hc_p] at hn
      have hB : B₀ < valAt init (n₁ - (p + 1)) := init_bound_lt_valAt init hR_valid (n₁ - (p + 1))
      have hlt := lt_of_le_of_lt hm_le_B₀ hB
      omega
    · have hs₁ : n₁ = p + 1 + (n₁ - (p + 1)) := by omega
      have hs₂ : n₂ = p + 1 + (n₂ - (p + 1)) := by omega
      rw [hs₁, hs₂, hc_gt, hc_gt] at hn
      have hsub := (valAt_strictMono hR_valid).injective hn
      omega
  have hc_pit_K : pit c K = p := pit_eq_of_le hc_agree (le_refl K)
  have hc_rem_inv :
      ∀ s : ℕ, ∃ j, pit c j < p + 1 + s ∧ p + 1 + s + (stateAt init s).rem = pit c (j + 1) := by
    intro s
    induction s with
    | zero =>
      refine ⟨K, by rw [hc_pit_K]; omega, ?_⟩
      change p + 1 + 0 + m = pit c (K + 1)
      simp only [pit, hc_pit_K, hc_p]
      omega
    | succ s ih =>
      obtain ⟨j, hj_lt, hj_eq⟩ := ih
      cases hrem : (stateAt init s).rem with
      | zero =>
        have hpit : pit c (j + 1) = p + 1 + s := by omega
        refine ⟨j + 1, by omega, ?_⟩
        have hrem1 : (stateAt init (s + 1)).rem = valAt init s := by
          change (stepState (stateAt init s)).2.rem = (stepState (stateAt init s)).1
          simp [stepState, hrem]
        rw [hrem1]
        have hsucc : pit c (j + 2) = pit c (j + 1) + c (pit c (j + 1)) + 1 := rfl
        rw [hsucc, hpit, hc_gt]
        omega
      | succ r =>
        refine ⟨j, by omega, ?_⟩
        have hrem1 : (stateAt init (s + 1)).rem = r := by
          change (stepState (stateAt init s)).2.rem = r
          simp [stepState, hrem]
        rw [hrem1]
        omega
  have hc_isNonPit_iff : ∀ s : ℕ, isNonPit c (p + 1 + s) ↔ (stateAt init s).rem ≠ 0 := by
    intro s
    obtain ⟨j, hj_lt, hj_eq⟩ := hc_rem_inv s
    have hmono := pit_strictMono hc_pos
    constructor
    · intro hnp hrem0
      rw [hrem0, add_zero] at hj_eq
      exact hnp (j + 1) hj_eq.symm
    · intro hrem_ne k hkc
      have hlt_pit : pit c j < pit c k := by omega
      have hjk : j < k := hmono.lt_iff_lt.mp hlt_pit
      have hle_pit : pit c (j + 1) ≤ pit c k := hmono.monotone hjk
      omega
  have hc_digitList_inv : ∀ s : ℕ,
      digitList c (p + 1 + s) =
        digitList (sown c) (nonPitCount c (p + 1 + s)) ++ (stateAt init s).buf := by
    intro s
    induction s with
    | zero =>
      have hp_not_np : ¬ isNonPit c p := fun h => h K hc_pit_K
      have hcount0 : nonPitCount c (p + 1) = nonPitCount a p := by
        rw [nonPitCount_succ_of_not_isNonPit hp_not_np,
          nonPitCount_eq_of_le ha_lex.1.1 hc_pos hc_agree (le_refl p)]
      have hdl_c : digitList c (p + 1) = digitList a p ++ digitsMsf m := by
        rw [digitList_succ, hc_p, digitList_eq_of_eq_lt hc_agree]
      have hdl_sown :
          digitList (sown c) (nonPitCount c (p + 1)) = digitList (sown a) (nonPitCount a p) := by
        rw [hcount0]
        exact digitList_eq_of_eq_lt (fun j hj => sown_eq_of_lt_count ha_lex.1.1 hc_pos hc_agree hj)
      rw [add_zero, hdl_c, hdl_sown]
      exact hR_eq
    | succ s ih =>
      have hbuf := stateAt_buf_valid (init := init) hR_valid s
      have hdl_c : digitList c (p + 1 + (s + 1)) =
          digitList c (p + 1 + s) ++ digitsMsf (valAt init s) := by
        have heq : p + 1 + (s + 1) = (p + 1 + s) + 1 := by omega
        rw [heq, digitList_succ, hc_gt]
      rw [hdl_c, ih]
      cases hrem : (stateAt init s).rem with
      | zero =>
        have hnot : ¬ isNonPit c (p + 1 + s) := by
          rw [hc_isNonPit_iff s]
          simp [hrem]
        have heq : p + 1 + (s + 1) = (p + 1 + s) + 1 := by omega
        rw [heq, nonPitCount_succ_of_not_isNonPit hnot]
        have hbuf1 : (stateAt init (s + 1)).buf = (stateAt init s).buf ++ digitsMsf (valAt init s) := by
          change (stepState (stateAt init s)).2.buf = (stateAt init s).buf ++ digitsMsf (stepState (stateAt init s)).1
          simp [stepState, hrem]
        rw [hbuf1, List.append_assoc]
      | succ r =>
        have hnp : isNonPit c (p + 1 + s) := by
          rw [hc_isNonPit_iff s]
          simp [hrem]
        have heq : p + 1 + (s + 1) = (p + 1 + s) + 1 := by omega
        rw [heq, nonPitCount_succ_of_isNonPit hnp, digitList_succ, sown_nonPitCount hnp, hc_gt]
        have hspec := nextNonPit_spec hbuf (stateAt init s).bound
        dsimp only at hspec
        have hval_eq : valAt init s = (nextNonPit (stateAt init s).buf (stateAt init s).bound).1 := by
          change (stepState (stateAt init s)).1 = _
          simp [stepState, hrem]
        have hbuf_eq : (stateAt init (s + 1)).buf = (nextNonPit (stateAt init s).buf (stateAt init s).bound).2 := by
          change (stepState (stateAt init s)).2.buf = _
          simp [stepState, hrem]
        rw [← hval_eq, ← hbuf_eq] at hspec
        rw [List.append_assoc, hspec.2.2, ← List.append_assoc]
  have hc_digitAt : ∀ k, digitAt c k = digitAt (sown c) k := by
    intro k
    set s := Nat.nth (isNonPit c) k + 1
    set N := p + 1 + s
    have hk_count : k + 1 ≤ nonPitCount c N := by
      have h1 : k + 1 = nonPitCount c s := (nonPitCount_nth_add_one hc_pos k).symm
      rw [h1]
      exact nonPitCount_mono c (by omega)
    have hk_sown : k < (digitList (sown c) (nonPitCount c N)).length := by
      have := digitList_length_ge (sown_pos c) (nonPitCount c N)
      omega
    have hk_c : k < (digitList c N).length := by
      dsimp only [N]
      rw [hc_digitList_inv s, List.length_append]
      dsimp only [N] at hk_sown
      omega
    rw [← digitList_getD_eq_digitAt hc_pos hk_c,
      ← digitList_getD_eq_digitAt (sown_pos c) hk_sown]
    dsimp only [N] at hk_sown ⊢
    rw [hc_digitList_inv s, getD_append_left hk_sown]
  have hc_valid : Valid c := ⟨hc_pos, hc_inj, hc_digitAt⟩
  have hle : a p ≤ c p := ha_lex.2 c hc_valid p hc_agree
  rw [hc_p] at hle
  exact absurd hle (not_le_of_gt hK)

end OMA.S_oeis_a340347.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340347.main :=
  OMA.S_oeis_a340347.Proof.surjectivity_proof
