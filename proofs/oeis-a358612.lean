import OMAStatements.S_oeis_a358612

/-! The OEIS formulas all hold with the ordinary exponent wt(k)+2-i. The registered natural-number expression truncates before the addition. -/
namespace OMA.S_oeis_a358612
open Finset

/-- Binary word, most significant bit first; zero has the empty word. -/
def word : ℕ → List Bool
  | 0 => []
  | n+1 => word ((n+1)/2) ++ [decide ((n+1)%2 = 1)]

private lemma word_step (n : ℕ) (hn : 0 < n) :
    word n = word (n/2)++[decide (n%2 = 1)] := by cases n <;> simp_all [word]

private lemma wt_step (n : ℕ) (hn : 0 < n) :
    wt n = wt (n/2)+if n%2 = 1 then 1 else 0 := by
  simp [wt, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn.ne', List.count_cons]

private lemma weight_word (n : ℕ) : (word n).count true = wt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · simp [h0, word, wt]
    have hp := Nat.pos_of_ne_zero h0
    rw [word_step n hp, wt_step n hp, List.count_append, ih _ (by omega)]
    split_ifs <;> simp_all

private def prev (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => f i

private def step (b : Bool) (f : ℕ → ℚ) (i : ℕ) := i*f i+if b then prev f i else 0

/-- Coefficients obtained by processing the bits from left to right. -/
def coefficients (w : List Bool) : ℕ → ℚ :=
  w.foldl (fun f b i => (i:ℚ)*f i+if b then (match i with | 0 => 0 | j+1 => f j) else 0)
    (fun i => if i = 1 then 1 else 0)

@[simp] private lemma Cnil (i : ℕ) : coefficients [] i = if i = 1 then 1 else 0 := rfl
private lemma Csnoc (w : List Bool) (b : Bool) (i : ℕ) :
    coefficients (w++[b]) i = step b (coefficients w) i := by
  unfold coefficients step prev;rw [List.foldl_append];rfl

@[simp] private lemma Czero (w : List Bool) : coefficients w 0 = 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih => rw [Csnoc];cases b <;> simp [step, prev]
@[simp] private lemma Cone (w : List Bool) : coefficients w 1 = 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih => rw [Csnoc];cases b <;> simp [step, prev, ih]
private lemma support_bound (w : List Bool) (i : ℕ) (hh : w.count true+1 < i) :
    coefficients w i = 0 := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp at hh;simp [show i ≠ 1 by omega]
  | append_singleton w b ih =>
    rw [Csnoc];cases b
    · simp at hh;simp [step, ih _ hh]
    · cases i with
      | zero => simp [step, prev]
      | succ i =>
        simp at hh
        simp [step, prev, ih i (by omega), ih (i+1) (by omega)]

private abbrev B (n i : ℕ) := coefficients (word n) i
private abbrev R (n i : ℕ) := coefficients (word n++[true]) i

private lemma row_succ (n i : ℕ) : R n (i+1) = (i+1:ℚ)*B n (i+1)+B n i := by
  unfold R;rw [Csnoc];simp [step, prev, B]

private lemma Rbase (i : ℕ) : R 0 i = (if i = 1 ∨ i = 2 then 1 else 0) := by
  cases i with
  | zero => simp [R]
  | succ i =>
    rw [row_succ];simp only [B, word, Cnil]
    rcases i with _ | _ | i <;> simp

private lemma Rrec (n i : ℕ) (hn : 0 < n) :
    R n (i+2) = ((i+2:ℕ):ℚ)*R (n/2) (i+2)+R (n/2) (i+1)-
      (if n%2 = 0 then (R n (i+1)+R (n/2) (i+1))/(i+1:ℚ) else 0) := by
  let w := word (n/2)
  by_cases h : n%2 = 0
  · have hw : word n = w++[false] := by rw [word_step n hn];simp [h, w]
    simp only [R, hw, Csnoc, step, prev, h, if_true, Bool.false_eq_true, if_false, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one, add_zero]
    field_simp;ring
  · have ho : n%2 = 1 := by omega
    have hw : word n = w++[true] := by rw [word_step n hn];simp [ho, w]
    rw [if_neg h, sub_zero]
    change coefficients ((word n)++[true]) (i+2) = _
    rw [hw, Csnoc];simp [step, prev, R, w]

/-- The binary coefficient transfer computes the triangle from its original PARI recurrence. -/
theorem transfer (n i : ℕ) : T n i = coefficients (word n++[true]) i := by
  change T n i = R n i
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    induction i using Nat.twoStepInduction with
    | zero => simp [T, R]
    | one => by_cases h0 : n = 0 <;> simp [T, R, h0, Nat.pos_of_ne_zero]
    | more i _ hrow =>
      by_cases h0 : n = 0
      · subst n;rw [Rbase];cases i <;> simp [T]
      · have hn := Nat.pos_of_ne_zero h0
        rw [Rrec n i hn, T]
        simp only [h0, Nat.add_one_ne_zero, or_self]
        rw [ih (n/2) (by omega) (i+2), ih (n/2) (by omega) (i+1), hrow]
        push_cast;ring








def excBit {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : ℕ) : Bool :=
  if hp : p < N then decide ((⟨p, hp⟩ : Fin N) < σ ⟨p, hp⟩) else false

/-- Prescribe consecutive excedance bits starting at offset p. -/
def Fits {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b::v => excBit σ p = b ∧ Fits σ (p+1) v

noncomputable def countFits (N p : ℕ) (w : List Bool) : ℕ := by
  classical
  exact Fintype.card {σ : Equiv.Perm (Fin N) // Fits σ p w}

private def insertPerm {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N+1)) :=
  (finSuccEquiv' j).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' t).symm)

@[simp] private lemma insert_at {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) :
    insertPerm j t τ j = t := by simp [insertPerm]
@[simp] private lemma insert_other {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) (i : Fin N) :
    insertPerm j t τ (j.succAbove i) = t.succAbove (τ i) := by simp [insertPerm]

private noncomputable def insertEquiv {N : ℕ} (j : Fin (N+1)) :
    Fin (N+1) × Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin (N+1)) :=
  Equiv.ofBijective (fun x => insertPerm j x.1 x.2) <| by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · rintro ⟨t, τ⟩ ⟨s, σ⟩ h
      change insertPerm j t τ = insertPerm j s σ at h
      have he := DFunLike.congr_fun h j
      simp only [insert_at] at he;subst s
      congr 1;apply Equiv.ext;intro i
      apply Fin.succAbove_right_injective (p:=t)
      simpa only [insert_other] using DFunLike.congr_fun h (j.succAbove i)
    · simp [Fintype.card_perm, Nat.factorial_succ]

private lemma insert_bit {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) (ht : t ≤ j)
    (q : ℕ) (hj : j.val ≤ q) : excBit (insertPerm j t τ) (q+1) = excBit τ q := by
  by_cases hq : q < N
  · let i : Fin N := ⟨q, hq⟩
    have hj' : j ≤ i.castSucc := hj
    have he : (⟨q+1, by omega⟩ : Fin (N+1)) = j.succAbove i :=
      (Fin.succAbove_of_le_castSucc j i hj').symm
    simp only [excBit, dif_pos (show q+1 < N+1 by omega), dif_pos hq]
    rw [he, insert_other, Fin.succAbove_of_le_castSucc _ _ hj']
    change decide (i.succ < t.succAbove (τ i)) = decide (i < τ i)
    by_cases ht' : t ≤ (τ i).castSucc
    · simp [Fin.succAbove_of_le_castSucc _ _ ht']
    · have ha := lt_of_not_ge ht'
      rw [Fin.succAbove_of_castSucc_lt _ _ ha]
      have : (τ i).val < i.val := lt_of_lt_of_le ha (le_trans ht hj')
      simp [Fin.lt_def, show ¬i.val+1 < (τ i).val by omega, show ¬i.val < (τ i).val by omega]
  · simp [excBit, hq, show ¬q+1 < N+1 by omega]

private lemma fits_insert {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) (ht : t ≤ j)
    (q : ℕ) (hj : j.val ≤ q) (w : List Bool) :
    Fits (insertPerm j t τ) (q+1) w ↔ Fits τ q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => simp only [Fits, insert_bit j t τ ht q hj, ih (q+1) (by omega)]

private lemma first_insert {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) :
    excBit (insertPerm j t τ) j.val = decide (j < t) := by simp [excBit, j.isLt]

private lemma below_card {N : ℕ} (j : Fin (N+1)) : Fintype.card {t : Fin (N+1) // t ≤ j} = j.val+1 := by
  let e : {t : Fin (N+1) // t ≤ j} ≃ Fin (j.val+1) :=
    { toFun := fun t => ⟨t.val.val, Nat.lt_succ_of_le t.property⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩, Nat.le_of_lt_succ i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

private lemma count_false (N p : ℕ) (hp : p < N+1) (w : List Bool) :
    countFits (N+1) p (false::w) = (p+1)*countFits N p w := by
  classical
  let j : Fin (N+1) := ⟨p, hp⟩
  let P (x : Fin (N+1) × Equiv.Perm (Fin N)) := x.1 ≤ j ∧ Fits x.2 p w
  let Q (σ : Equiv.Perm (Fin (N+1))) := Fits σ p (false::w)
  have he (x : Fin (N+1) × Equiv.Perm (Fin N)) : P x ↔ Q (insertEquiv j x) := by
    rcases x with ⟨t, τ⟩
    change (t ≤ j ∧ Fits τ p w) ↔ excBit (insertPerm j t τ) j.val = false ∧ Fits _ (p+1) w
    rw [first_insert];simp only [decide_eq_false_iff_not, not_lt]
    exact and_congr_right fun ht => (fits_insert j t τ ht p (le_refl _) w).symm
  let e := ((insertEquiv j).subtypeEquiv he).symm.trans (Equiv.subtypeProdEquivProd (p:=fun t => t ≤ j) (q:=fun τ => Fits τ p w))
  have hc := Fintype.card_congr e
  simpa [countFits, P, Q, Fintype.card_prod, below_card, j] using hc

private lemma count_split (N p : ℕ) (w : List Bool) :
    countFits N p (true::w)+countFits N p (false::w) = countFits N (p+1) w := by
  classical
  unfold countFits
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  simp only [Fits]
  let S := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun σ => Fits σ (p+1) w)
  have h := Finset.card_filter_add_card_filter_not (s:=S) (fun σ => excBit σ p = true)
  simpa only [S, Finset.filter_filter, Bool.not_eq_true, and_comm] using h

/-- Permutations with p initial unrestricted positions followed by the prescribed word. -/
noncomputable def F (p : ℕ) (w : List Bool) : ℚ :=
  countFits (p+w.length+1) p w

private lemma Fnil (p : ℕ) : F p [] = (p+1).factorial := by
  classical
  unfold F;rw [List.length_nil, Nat.add_zero]
  apply congrArg (Nat.cast (R:=ℚ))
  unfold countFits
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (p+1)) => Fits σ p [])) = Finset.univ :=
    Finset.filter_eq_self.mpr (fun _ _ => True.intro)
  rw [he, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma Ffalse (p : ℕ) (w : List Bool) :
    F p (false::w) = (p+1:ℚ)*F p w := by
  have hc := count_false (p+w.length+1) p (by omega) w
  have he : p+(false::w).length+1 = p+w.length+1+1 := by simp;omega
  simpa [F, Nat.add_assoc] using congrArg (Nat.cast (R:=ℚ)) hc

private lemma Ftrue (p : ℕ) (w : List Bool) :
    F p (true::w) = F (p+1) w-(p+1:ℚ)*F p w := by
  have h := count_split (p+1+w.length+1) p w
  have hs : F p (true::w)+F p (false::w) = F (p+1) w := by
    simpa [F, show p+1+w.length = p+(w.length+1) by omega] using congrArg (Nat.cast (R:=ℚ)) h
  rw [←hs, Ffalse];ring

private lemma Fzeros (p m : ℕ) :
    F p (List.replicate m false) = (p+1:ℚ)^m*(p+1).factorial := by
  induction m with
  | zero => simp [Fnil]
  | succ m ih => rw [List.replicate_succ, Ffalse, ih, pow_succ];ring

private def alt (j : ℕ) : ℚ := (-1)^j
@[simp] private lemma alt_zero : alt 0 = 1 := rfl
private lemma alt_succ (j : ℕ) : alt (j+1) = -alt j := by simp [alt, pow_succ]
private lemma alt_square (j : ℕ) : alt j * alt j = 1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [alt_succ];simpa using ih

private lemma transfer_sum (w v : List Bool) :
    F 0 (w++v) = alt (w.count true)*∑ j∈range (w.count true+1),
      alt j*coefficients w (j+1)*F j v := by
  induction w using List.reverseRecOn generalizing v with
  | nil => simp [alt]
  | append_singleton w b ih =>
    let d := w.count true
    have hz : coefficients w (d+1+1) = 0 := support_bound _ _ (by dsimp [d];omega)
    cases b
    · rw [List.append_assoc, ih]
      simp only [List.singleton_append, List.count_append,
        List.count_singleton, Bool.false_eq_true,
        Ffalse, Csnoc, step, if_false, add_zero, Nat.cast_add, Nat.cast_one]
      congr 1;apply Finset.sum_congr rfl;intros;ring
    · rw [List.append_assoc, ih]
      simp only [List.singleton_append, List.count_append, List.count_singleton_self, Csnoc, step,
        if_true, prev, Ftrue, Nat.cast_add, Nat.cast_one]
      change alt d*(∑ j∈range (d+1), alt j*coefficients w (j+1)*(F (j+1) v-(j+1:ℚ)*F j v)) = 
        alt (d+1)*∑ j∈range (d+1+1), alt j*((j+1:ℚ)*coefficients w (j+1)+coefficients w j)*F j v
      let A (j : ℕ) := alt j*(j+1:ℚ)*coefficients w (j+1)*F j v
      let B (j : ℕ) := alt j*coefficients w (j+1)*F (j+1) v
      let D (j : ℕ) := alt j*coefficients w j*F j v
      have hA : ∑ j∈range (d+1+1), A j = ∑ j∈range (d+1), A j := by
        rw [Finset.sum_range_succ];simp [A, hz]
      have hD : ∑ j∈range (d+1+1), D j = -(∑ j∈range (d+1), B j) := by
        rw [Finset.sum_range_succ'];simp only [D, alt_zero, Czero, mul_zero, zero_mul, add_zero,
          alt_succ, neg_mul, Finset.sum_neg_distrib, B]
      have hR : (∑ j∈range (d+1+1), alt j*((j+1:ℚ)*coefficients w (j+1)+coefficients w j)*F j v)
           = ∑ j∈range (d+1+1), A j + ∑ j∈range (d+1+1), D j := by
        rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intros;dsimp [A, D];ring
      have hL : (∑ j∈range (d+1), alt j*coefficients w (j+1)*(F (j+1) v-(j+1:ℚ)*F j v))
           = ∑ j∈range (d+1), B j - ∑ j∈range (d+1), A j := by
        rw [←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intros;dsimp [A, B];ring
      rw [hR, hL, hD, hA, alt_succ];ring

private lemma wordNatBit (b : Bool) (n : ℕ) (hn : Nat.bit b n ≠ 0) :
    word (Nat.bit b n) = word n++[b] := by
  rw [word_step _ (Nat.pos_of_ne_zero hn)]
  cases b <;> simp [Nat.bit_val, show (2*n+1)/2 = n by omega]

private lemma word_length (n : ℕ) : (word n).length = n.size := by
  induction n using Nat.binaryRec' with
  | zero => simp [word]
  | bit b n h ih =>
    have hn := Nat.bit_ne_zero_iff.mpr h
    rw [wordNatBit _ _ hn, Nat.size_bit hn, List.length_append, ih];rfl

private lemma word_digit (n j : ℕ) (hj : j < (word n).length) :
    (word n)[j]?.getD false = n.testBit ((word n).length-1-j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, word] at hj
    have hpos := Nat.pos_of_ne_zero hn
    let w := word (n/2)
    have hw := word_step n hpos
    rw [hw, List.length_append] at hj ⊢
    change j < w.length+1 at hj
    by_cases h : j < w.length
    · rw [List.getElem?_append_left h, ih (n/2) (by omega) h]
      rw [Nat.testBit_div_two];congr 1;change w.length-1-j+1 = w.length+1-1-j;omega
    · have he : j = w.length := by omega
      rw [List.getElem?_append_right (le_of_not_gt h)]
      simp [he, w, Nat.testBit_zero]

private lemma fits_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : ℕ) (w : List Bool) :
    Fits σ p w ↔ ∀ j, j < w.length → excBit σ (p+j) = w[j]?.getD false := by
  induction w generalizing p with
  | nil => simp [Fits]
  | cons b w ih =>
    simp only [Fits, ih, List.length_cons]
    constructor
    · rintro ⟨hb, hw⟩ (_|j) hj
      · simpa using hb
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j+1) (by omega)

private lemma exc_mem {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : ℕ) :
    k+1 ∈ ((Finset.univ.filter fun p : Fin N => p < σ p).image fun p => p.val+1) ↔ excBit σ k = true := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_right_cancel_iff]
  by_cases hk : k < N
  · simp [excBit, hk];constructor
    · rintro ⟨p, h, rfl⟩;exact h
    · intro h;exact ⟨⟨k, hk⟩, h, rfl⟩
  · simp [excBit, hk];intro p hp he;have := p.isLt;omega

private lemma mask_mem (n k : ℕ) :
    k+1 ∈ (((Finset.Ico 1 (n.size+1)).filter fun i => n.testBit (i-1)).image
      fun i => n.size+1-i) ↔ k < n.size ∧ n.testBit (n.size-1-k) = true := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨⟨h1, h2⟩, hd⟩, he⟩
    exact ⟨by omega, (show i-1 = n.size-1-k by omega) ▸ hd⟩
  · rintro ⟨h, hd⟩
    exact ⟨n.size-k, ⟨⟨by omega, by omega⟩, (show n.size-1-k = n.size-k-1 by omega) ▸ hd⟩, by omega⟩

private lemma sets_iff (n : ℕ) (σ : Equiv.Perm (Fin (n.size+1))) :
    ((Finset.univ.filter fun p : Fin (n.size+1) => p < σ p).image fun p => p.val+1) = 
      (((Finset.Ico 1 (n.size+1)).filter fun i => n.testBit (i-1)).image fun i => n.size+1-i)
      ↔ Fits σ 0 (word n) := by
  rw [fits_iff]
  constructor
  · intro he j hj
    have hbit : excBit σ j = true ↔ j < n.size ∧ n.testBit (n.size-1-j) = true := by
      rw [←exc_mem, he, mask_mem]
    rw [word_digit n j hj, word_length];simp only [Nat.zero_add]
    rw [word_length] at hj
    exact Bool.eq_iff_iff.mpr (hbit.trans (and_iff_right hj))
  · intro h;ext k
    cases k with
    | zero =>
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨_, _, he⟩;omega
      · rintro ⟨i, ⟨⟨_, hh⟩, _⟩, he⟩;omega
    | succ k =>
      rw [exc_mem, mask_mem]
      by_cases hk : k < n.size
      · have hj : k < (word n).length := by rwa [word_length]
        have he := h k hj
        rw [word_digit n k hj, word_length, Nat.zero_add] at he
        simp [hk, he]
      · simp only [hk, false_and, iff_false]
        by_cases hn : k < n.size+1
        · have big := (σ ⟨k, hn⟩).isLt
          simp [excBit, hn, Fin.lt_def];omega
        · simp [excBit, hn]

private lemma count_word (n : ℕ) : (A329369 n:ℚ) = F 0 (word n) := by
  classical
  unfold F;rw [Nat.zero_add, word_length]
  apply congrArg (Nat.cast (R:=ℚ))
  unfold A329369 countFits;rw [Fintype.card_subtype]
  apply congrArg Finset.card;ext σ;simp [sets_iff]

private lemma word_scaled (k m : ℕ) :
    word (2^m*(2*k+1)) = (word k++[true])++List.replicate m false := by
  induction m with
  | zero => simp;simpa [Nat.bit_val] using wordNatBit true k (by simp [Nat.bit_val])
  | succ m ih =>
    let a := 2^m*(2*k+1)
    have hp : 0 < a := by dsimp [a];positivity
    rw [show 2^(m+1)*(2*k+1) = Nat.bit false a by simp [Nat.bit_val, a, pow_succ];ring,
      wordNatBit _ _ (by simp [Nat.bit_val, hp.ne']), show word a = _ from ih]
    simp [List.replicate_succ', List.append_assoc]

private lemma alt_sub (d j : ℕ) (hj : j ≤ d) : alt (d-j) = alt d*alt j := by
  have ht : alt d = alt (d-j)*alt j := by
    simp only [alt, ←pow_add, Nat.sub_add_cancel hj]
  rw [ht, mul_assoc, alt_square, mul_one]

/-- Kurkov's alternating sum, with the exponent written as a nonnegative difference. -/
theorem permutation_formula (m k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (wt k+2), (i.factorial:ℚ)*(i:ℚ)^m*T k i*(-1)^(wt k+2-i) = 
      (A329369 (2^m*(2*k+1)):ℚ) := by
  rw [count_word, word_scaled, transfer_sum, Finset.mul_sum,
    ←Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [List.count_append, List.count_singleton_self, weight_word]
  rw [show wt k+2+1-1 = wt k+1+1 by omega]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_comm 1 j, transfer, Fzeros]
  have hle : j ≤ wt k+1 := by simp at hj;omega
  change _*alt (wt k+2-(j+1)) = _
  rw [show wt k+2-(j+1) = wt k+1-j by omega, alt_sub _ _ hle]
  push_cast;ring

/-- The registered exponent subtracts before adding 2, which truncates in ℕ. -/
theorem registered_sign_counterexample :
    (∑ i ∈ Finset.Icc 1 (wt 0+2),
      (i.factorial:ℚ)*(i:ℚ)^0*T 0 i*(-1)^(wt 0-i+2)) ≠ (A329369 1:ℚ) := by
  have hc := (permutation_formula 0 0).symm
  have hw : wt 0 = 0 := by simp [wt]
  have hr1 : T 0 1 = 1 := by rw [T];norm_num
  have hr2 : T 0 2 = 1 := by rw [T];norm_num
  have hI : Finset.Icc 1 (0+2) = ({1, 2} : Finset ℕ) := by decide
  rw [hw, hI] at hc ⊢
  norm_num [hr1, hr2, Nat.factorial] at hc ⊢
  rw [hc];norm_num

end OMA.S_oeis_a358612

open OMA.S_oeis_a358612 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a358612.main) := by
  rintro ⟨_,hs,_⟩
  apply registered_sign_counterexample
  simpa only [pow_zero,one_mul,mul_zero,zero_add] using hs 0 0
