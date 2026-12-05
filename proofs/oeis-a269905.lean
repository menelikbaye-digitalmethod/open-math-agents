import OMAStatements.S_oeis_a269905

open OMA.S_oeis_a269905

namespace OMA.S_oeis_a269905

-- Working with twice each rank minus the maximum rank turns a balanced
-- magic line into a sum of zero and complementary ranks into negatives.
private def centered (size : ℕ) (rank : ℤ) : ℤ :=
  2 * rank - ((size : ℤ) - 1)

private def ZeroLines {n : ℕ} (f : Fin n → Fin n → ℤ) : Prop :=
  (∀ i, ∑ j, f i j = 0) ∧ (∀ j, ∑ i, f i j = 0) ∧
    (∑ i, f i i) = 0 ∧ (∑ i, f i i.rev) = 0

private structure CenteredSquare (n : ℕ) where
  entry : Fin n → Fin n → ℤ
  distinct : Function.Injective (fun p : Fin n × Fin n => entry p.1 p.2)
  ranks : ∀ i j, ∃ r : Fin (n * n), entry i j = centered (n * n) r.val
  lines : ZeroLines entry

private theorem centered_rev {n : ℕ} (i : Fin n) :
    centered n i.rev.val = -centered n i.val := by
  have hi := i.isLt
  have hrev : i.rev.val = n - 1 - i.val := by simp [Fin.rev]; omega
  unfold centered
  omega

private theorem centered_sum (n : ℕ) : ∑ i : Fin n, centered n i.val = 0 := by
  have h := (Fin.rev_bijective (n := n)).sum_comp (fun i => centered n i.val)
  simp_rw [centered_rev, Finset.sum_neg_distrib] at h
  omega

-- In odd order, sum and difference give the two base-n digits.
-- Reversal negates the shifted coordinate, so along either diagonal one
-- digit is zero and the other runs through every centered digit.
private theorem exists_oddSquare (n : ℕ) (hn : Odd n) : Nonempty (CenteredSquare n) := by
  have : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  let base := (ZMod.finEquiv n).toEquiv
  let w : Fin n → ZMod n := fun i => 2 * base i + 1
  have htwo : IsUnit (2 : ZMod n) := by
    exact (ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_left
  have double_bij : Function.Bijective (fun v : ZMod n => 2 * v) := by
    obtain ⟨u, hu⟩ := htwo
    rw [← hu]
    exact u.mulLeft_bijective
  have w_bij : Function.Bijective w :=
    (Equiv.addRight (1 : ZMod n)).bijective.comp (double_bij.comp base.bijective)
  let z := Equiv.ofBijective w w_bij
  have hzrev (i : Fin n) : z i.rev = -z i := by
    have hrev : i.rev.val = n - 1 - i.val := by simp [Fin.rev]; omega
    have hsum : i.rev.val + i.val + 1 = n := by have := i.isLt; omega
    have hb (j : Fin n) : base j = (j.val : ZMod n) := by
      have hj : (base j).val = j.val := by
        cases n with
        | zero => exact j.elim0
        | succ n => rfl
      simpa only [hj] using (ZMod.natCast_zmod_val (base j)).symm
    have hc := congrArg (fun a : ℕ => (a : ZMod n)) hsum
    push_cast at hc
    rw [ZMod.natCast_self] at hc
    change 2 * base i.rev + 1 = -(2 * base i + 1)
    rw [hb, hb]
    linear_combination 2 * hc
  let digit : ZMod n → ℤ := fun v => centered n (z.symm v).val
  have digit_zero : digit 0 = 0 := by
    have hf : (z.symm 0).rev = z.symm 0 := by
      apply z.injective
      rw [hzrev, z.apply_symm_apply, neg_zero]
    have hc := centered_rev (z.symm 0)
    rw [hf] at hc
    change centered n (z.symm 0).val = 0
    omega
  have digit_sum {g : Fin n → ZMod n} (hg : Function.Bijective g) :
      ∑ i, digit (g i) = 0 := by
    exact ((z.symm.bijective.comp hg).sum_comp (fun i => centered n i.val)).trans
      (centered_sum n)
  let encode : Fin n × Fin n → Fin (n * n) := fun (i, j) =>
    finProdFinEquiv (z.symm (z i + z j), z.symm (z i - z j))
  let f : Fin n → Fin n → ℤ := fun i j =>
    (n : ℤ) * digit (z i + z j) + digit (z i - z j)
  have hrank (i j) : f i j = centered (n * n) (encode (i, j)).val := by
    simp [f, digit, centered, encode, finProdFinEquiv]
    ring
  refine ⟨⟨f, ?_, fun i j => ⟨encode (i,j), hrank i j⟩, ?_⟩⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ heq
    change f i j = f i' j' at heq
    rw [hrank, hrank] at heq
    have he : encode (i,j) = encode (i',j') := by
      apply Fin.ext
      unfold centered at heq
      omega
    have hp := finProdFinEquiv.injective he
    have ha := z.symm.injective (congrArg Prod.fst hp)
    have hs := z.symm.injective (congrArg Prod.snd hp)
    apply Prod.ext
    · apply z.injective
      apply double_bij.injective
      change 2 * z i = 2 * z i'
      linear_combination ha + hs
    · apply z.injective
      apply double_bij.injective
      change 2 * z j = 2 * z j'
      linear_combination ha - hs
  · have hdouble : ∑ i, digit (2 * z i) = 0 := digit_sum (double_bij.comp z.bijective)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ha : ∑ j, digit (z i + z j) = 0 :=
        digit_sum (g := fun j => z i + z j) ((Equiv.addLeft (z i)).bijective.comp z.bijective)
      have hs : ∑ j, digit (z i - z j) = 0 :=
        digit_sum (g := fun j => z i - z j) ((Equiv.subLeft (z i)).bijective.comp z.bijective)
      rw [ha, hs]
      ring
    · intro j
      simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ha : ∑ i, digit (z i + z j) = 0 :=
        digit_sum (g := fun i => z i + z j) ((Equiv.addRight (z j)).bijective.comp z.bijective)
      have hs : ∑ i, digit (z i - z j) = 0 :=
        digit_sum (g := fun i => z i - z j) ((Equiv.subRight (z j)).bijective.comp z.bijective)
      rw [ha, hs]
      ring
    · simp only [f, ← two_mul, sub_self, digit_zero, add_zero, ← Finset.mul_sum, hdouble,
        mul_zero]
    · simpa only [f, hzrev, add_neg_cancel, sub_neg_eq_add, digit_zero, mul_zero,
        zero_add, ← two_mul] using hdouble

-- A border uses complementary pairs. The first component labels a pair,
-- and the Boolean selects the higher member.
private def signedEntry (K : ℤ) (p : ℕ × Bool) : ℤ :=
  if p.2 then K - 2 * p.1 else 2 * p.1 - K

private structure BorderPattern (n : ℕ) where
  side : Fin n ⊕ Fin n → ℕ × Bool
  injective : Function.Injective (fun j => (side j).1)
  bounds : ∀ j, 2 ≤ (side j).1 ∧ (side j).1 < 2 * n + 2
  top : ∀ K, ∑ j : Fin n, signedEntry K (side (.inl j)) = 2 * K - 2
  left : ∀ K, ∑ i : Fin n, signedEntry K (side (.inr i)) = 2

private def pattern4 : Fin 4 ⊕ Fin 4 → ℕ × Bool :=
  Sum.elim ![(2, true), (3, true), (4, true), (8, false)]
    ![(5, false), (6, true), (7, true), (9, false)]

private def pattern6 : Fin 6 ⊕ Fin 6 → ℕ × Bool :=
  Sum.elim ![(2, true), (3, true), (4, true), (5, true), (6, false), (7, false)]
    ![(8, false), (9, true), (10, true), (11, false), (12, true), (13, false)]

private theorem border4 : Nonempty (BorderPattern 4) := by
  refine ⟨⟨pattern4, ?_, ?_, ?_, ?_⟩⟩
  · change ∀ i j : Fin 4 ⊕ Fin 4, (pattern4 i).1 = (pattern4 j).1 → i = j
    decide
  · decide
  · intro K
    simp [Fin.sum_univ_succ, pattern4, signedEntry]
    ring
  · intro K
    simp [Fin.sum_univ_succ, pattern4, signedEntry]
    ring

private theorem border6 : Nonempty (BorderPattern 6) := by
  refine ⟨⟨pattern6, ?_, ?_, ?_, ?_⟩⟩
  · change ∀ i j : Fin 6 ⊕ Fin 6, (pattern6 i).1 = (pattern6 j).1 → i = j
    decide
  · decide
  · intro K
    simp [Fin.sum_univ_succ, pattern6, signedEntry]
    ring
  · intro K
    simp [Fin.sum_univ_succ, pattern6, signedEntry]
    ring

-- Two consecutive labels at the middle have the same total as the two at
-- the ends, so this four-term block contributes zero for every K.
private def padding (start : ℕ) (i : Fin 4) : ℕ × Bool :=
  (start + i.val, decide (i.val = 0 ∨ i.val = 3))

private theorem padding_sum (K : ℤ) (start : ℕ) :
    ∑ i : Fin 4, signedEntry K (padding start i) = 0 := by
  simp [Fin.sum_univ_succ, padding, signedEntry]
  ring

private theorem extendPattern {n : ℕ} (p : BorderPattern n) :
    Nonempty (BorderPattern (n + 4)) := by
  let split : Fin (n + 4) ≃ Fin n ⊕ Fin 4 := finSumFinEquiv.symm
  let rearrange : (Fin (n + 4) ⊕ Fin (n + 4)) ≃ ((Fin n ⊕ Fin n) ⊕ (Fin 4 ⊕ Fin 4)) :=
    (Equiv.sumCongr split split).trans (Equiv.sumSumSumComm _ _ _ _)
  let extra : Fin 4 ⊕ Fin 4 → ℕ × Bool :=
    Sum.elim (padding (2 * n + 2)) (padding (2 * n + 6))
  let merged := Sum.elim p.side extra
  have extra_ge (j) : 2 * n + 2 ≤ (extra j).1 := by
    cases j with
    | inl i => simp [extra, padding]
    | inr i => simp only [extra, Sum.elim_inr, padding]; omega
  have extra_lt (j) : (extra j).1 < 2 * (n + 4) + 2 := by
    cases j with
    | inl i => have := i.isLt; simp [extra, padding]; omega
    | inr i => have := i.isLt; simp [extra, padding]; omega
  have extra_inj : Function.Injective (fun j => (extra j).1) := by
    intro j k h
    rcases j with i | i <;> rcases k with l | l <;>
      simp only [extra, Sum.elim_inl, Sum.elim_inr, padding] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := i.isLt
      omega
    · have := l.isLt
      omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have merged_inj : Function.Injective (fun j => (merged j).1) := by
    intro j k h
    rcases j with i | i <;> rcases k with l | l <;>
      simp only [merged, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (p.injective h)
    · have := (p.bounds i).2
      have := extra_ge l
      omega
    · have := (p.bounds l).2
      have := extra_ge i
      omega
    · exact congrArg Sum.inr (extra_inj h)
  refine ⟨⟨fun j => merged (rearrange j), merged_inj.comp rearrange.injective,
    ?_, ?_, ?_⟩⟩
  · intro j
    rcases h : rearrange j with i | i
    · have := p.bounds i
      simp only [merged, Sum.elim_inl]
      omega
    · have := extra_ge i
      have := extra_lt i
      simp only [merged, Sum.elim_inr]
      omega
  · intro K
    rw [← split.symm.sum_comp (fun j => signedEntry K (merged (rearrange (.inl j))))]
    rw [Fintype.sum_sum_type]
    simp [rearrange, split, merged, extra, p.top, padding_sum]
  · intro K
    rw [← split.symm.sum_comp (fun j => signedEntry K (merged (rearrange (.inr j))))]
    rw [Fintype.sum_sum_type]
    simp [rearrange, split, merged, extra, p.left, padding_sum]

private theorem exists_pattern (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    Nonempty (BorderPattern n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h4 : n = 4
    · exact h4 ▸ border4
    by_cases h6 : n = 6
    · exact h6 ▸ border6
    have hmod : n % 2 = 0 := Nat.even_iff.mp he
    let m := n - 4
    have hm : m + 4 = n := by omega
    exact hm ▸ extendPattern (ih m (by omega) (by omega) (Nat.even_iff.mpr (by omega))).some

private def middle {n : ℕ} (i : Fin n) : Fin (n + 2) := i.castSucc.succ

private def withEnds {α : Type} {n : ℕ} (l : α) (f : Fin n → α) (r : α) :
    Fin (n + 2) → α :=
  Fin.cases l (Fin.lastCases r f)

@[simp] private theorem withEnds_zero {α : Type} {n : ℕ} (l r : α) (f : Fin n → α) :
    withEnds l f r 0 = l := by simp [withEnds]

@[simp] private theorem withEnds_middle {α : Type} {n : ℕ} (l r : α) (f : Fin n → α)
    (i : Fin n) : withEnds l f r (middle i) = f i := by simp [withEnds, middle]

@[simp] private theorem withEnds_last {α : Type} {n : ℕ} (l r : α) (f : Fin n → α) :
    withEnds l f r (Fin.last (n + 1)) = r := by simp [withEnds, ← Fin.succ_last]

private theorem indexCases {n : ℕ} {P : Fin (n + 2) → Prop}
    (h0 : P 0) (hm : ∀ i : Fin n, P (middle i)) (h1 : P (Fin.last (n + 1))) :
    ∀ i, P i :=
  Fin.cases h0 (Fin.lastCases (by simpa only [Fin.succ_last] using h1) hm)

private theorem sumEnds {n : ℕ} (f : Fin (n + 2) → ℤ) :
    ∑ i, f i = f 0 + (∑ j : Fin n, f (middle j)) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [middle, Fin.succ_last, add_assoc]

@[simp] private theorem rev_middle {n : ℕ} (i : Fin n) :
    (middle i).rev = middle i.rev := by
  simp only [middle, Fin.rev_succ, Fin.rev_castSucc]
  apply Fin.ext
  rfl

private theorem signedEntry_flip (K : ℤ) (z : ℕ × Bool) (flip : Bool) :
    signedEntry K (z.1, xor z.2 flip) =
      if flip then -signedEntry K z else signedEntry K z := by
  rcases z with ⟨l, b⟩
  cases b <;> cases flip <;> simp [signedEntry]

private theorem extendSquare {n : ℕ} (hn : 0 < n) (sq : CenteredSquare n)
    (pattern : BorderPattern n) : Nonempty (CenteredSquare (n + 2)) := by
  let K : ℤ := ((n : ℤ) + 2) ^ 2 - 1
  let C : ℤ := (n : ℤ) ^ 2 - 1
  let top : Fin n → ℤ := fun j => signedEntry K (pattern.side (.inl j))
  let left : Fin n → ℤ := fun i => signedEntry K (pattern.side (.inr i))
  let f : Fin (n + 2) → Fin (n + 2) → ℤ :=
    withEnds (withEnds (-K) top (2 - K))
      (fun i => withEnds (left i) (sq.entry i) (-left i))
      (withEnds (K - 2) (fun j => -top j) K)
  have hK : K = C + 4 * (n : ℤ) + 4 := by dsimp [K, C]; ring
  have hC : 0 ≤ C := by
    have h : (1 : ℤ) ≤ n := by exact_mod_cast hn
    dsimp [C]
    nlinarith
  have hc (i j : Fin n) :
      ∃ r : Fin (n * n), sq.entry i j = 2 * (r.val : ℤ) - C := by
    obtain ⟨r, hr⟩ := sq.ranks i j
    refine ⟨r, ?_⟩
    rw [hr]
    simp [centered, C, pow_two]
  have hband (i j : Fin n) : -C ≤ sq.entry i j ∧ sq.entry i j ≤ C := by
    obtain ⟨r, hr⟩ := hc i j
    have hlt : (r.val : ℤ) < (n : ℤ)^2 := by
      simpa [pow_two] using (show (r.val : ℤ) < ((n * n : ℕ) : ℤ) by exact_mod_cast r.isLt)
    have hzero : 0 ≤ (r.val : ℤ) := by positivity
    rw [hr]
    constructor <;> dsimp [C] at * <;> omega
  let label : Fin 2 ⊕ (Fin n ⊕ Fin n) → ℕ × Bool :=
    Sum.elim (fun j => (j.val, false)) pattern.side
  have label_lt (j) : (label j).1 < 2 * n + 2 := by
    cases j with
    | inl i => have := i.isLt; change i.val < _; omega
    | inr i => exact (pattern.bounds i).2
  have label_inj : Function.Injective (fun j => (label j).1) := by
    intro j k h
    rcases j with i | i <;> rcases k with l | l <;>
      simp only [label, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · have := i.isLt
      have := (pattern.bounds l).1
      omega
    · have := (pattern.bounds i).1
      have := l.isLt
      omega
    · exact congrArg Sum.inr (pattern.injective h)
  let last := Fin.last (n + 1)
  let loc : (Fin 2 ⊕ (Fin n ⊕ Fin n)) → Bool → Fin (n + 2) × Fin (n + 2) :=
    fun j flip =>
      match j with
      | .inl i => (if flip then last else 0, if (i == 1) != flip then last else 0)
      | .inr (.inl i) => (if flip then last else 0, middle i)
      | .inr (.inr i) => (middle i, if flip then last else 0)
  let val : (Fin 2 ⊕ (Fin n ⊕ Fin n)) → Bool → ℤ :=
    fun j flip => signedEntry K ((label j).1, xor (label j).2 flip)
  have locVal (j) (flip) : f (loc j flip).1 (loc j flip).2 = val j flip := by
    rw [show val j flip = if flip then -signedEntry K (label j) else signedEntry K (label j)
      from signedEntry_flip K (label j) flip]
    rcases j with i | (i | i)
    · fin_cases i <;> cases flip <;> simp [loc, last, f, label, signedEntry]
    · cases flip <;> simp [loc, f, last, label, top]
    · cases flip <;> simp [loc, f, last, label, left]
  have classify (p : Fin (n + 2) × Fin (n + 2)) :
      (∃ i j : Fin n, p = (middle i, middle j)) ∨ ∃ j flip, p = loc j flip := by
    rcases p with ⟨i,j⟩
    revert j i
    refine indexCases ?_ ?_ ?_
    · refine indexCases ?_ ?_ ?_
      · exact Or.inr ⟨.inl 0, false, rfl⟩
      · exact fun j => Or.inr ⟨.inr (.inl j), false, rfl⟩
      · exact Or.inr ⟨.inl 1, false, rfl⟩
    · intro i
      refine indexCases ?_ ?_ ?_
      · exact Or.inr ⟨.inr (.inr i), false, rfl⟩
      · exact fun j => Or.inl ⟨i, j, rfl⟩
      · exact Or.inr ⟨.inr (.inr i), true, rfl⟩
    · refine indexCases ?_ ?_ ?_
      · exact Or.inr ⟨.inl 1, true, rfl⟩
      · exact fun j => Or.inr ⟨.inr (.inl j), true, rfl⟩
      · exact Or.inr ⟨.inl 0, true, rfl⟩
  have outside (j) (flip) : val j flip < -C ∨ C < val j flip := by
    have hlt : ((label j).1 : ℤ) < 2 * (n : ℤ) + 2 := by exact_mod_cast label_lt j
    dsimp [val, signedEntry]
    split <;> omega
  have unique (j k) (b c : Bool) (he : val j b = val k c) : j = k ∧ b = c := by
    have hj : ((label j).1 : ℤ) < 2 * (n : ℤ) + 2 := by exact_mod_cast label_lt j
    have hk : ((label k).1 : ℤ) < 2 * (n : ℤ) + 2 := by exact_mod_cast label_lt k
    have hl : (label j).1 = (label k).1 := by
      dsimp only [val, signedEntry] at he
      split at he <;> split at he <;> omega
    have heq := label_inj hl
    subst k
    refine ⟨rfl, ?_⟩
    cases h : (label j).2 <;> cases b <;> cases c <;>
      simp [val, signedEntry, h] at he ⊢ <;> omega
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · -- Interior ranks occupy the central interval. Each boundary label supplies
    -- two different values outside that interval, one on either side.
    intro p q he
    change f p.1 p.2 = f q.1 q.2 at he
    rcases classify p with ⟨i,j,rfl⟩ | ⟨j,b,rfl⟩ <;>
      rcases classify q with ⟨i',j',rfl⟩ | ⟨j',b',rfl⟩
    · simp only [f, withEnds_middle] at he
      have h := sq.distinct (a₁ := (i,j)) (a₂ := (i',j')) he
      cases h
      rfl
    · rw [locVal] at he
      simp only [f, withEnds_middle] at he
      have := hband i j
      have := outside j' b'
      omega
    · rw [locVal] at he
      simp only [f, withEnds_middle] at he
      have := hband i' j'
      have := outside j b
      omega
    · rw [locVal, locVal] at he
      obtain ⟨rfl,rfl⟩ := unique j j' b b' he
      rfl
  · intro i j
    have hsize : ((↑((n + 2) * (n + 2)) : ℤ) - 1) = K := by
      simp [K, pow_two]
    have hcenter (r : Fin ((n + 2) * (n + 2))) :
        centered ((n + 2) * (n + 2)) r.val = 2 * (r.val : ℤ) - K := by
      rw [centered, hsize]
    change ∃ r : Fin ((n + 2) * (n + 2)),
      f (i,j).1 (i,j).2 = centered ((n + 2) * (n + 2)) r.val
    generalize hp : (i,j) = p
    rcases classify p with ⟨i',j',rfl⟩ | ⟨k,b,rfl⟩
    · obtain ⟨r, hr⟩ := hc i' j'
      have hlt : r.val + (2*n+2) < (n+2)*(n+2) := by
        have := r.isLt
        nlinarith
      refine ⟨⟨r.val + (2*n+2), hlt⟩, ?_⟩
      rw [hcenter]
      simp only [f, withEnds_middle, hr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      omega
    · rw [locVal]
      have hlt := label_lt k
      have hlt' : (label k).1 < (n + 2) * (n + 2) := by nlinarith
      dsimp only [val, signedEntry]
      split
      · refine ⟨⟨(n+2)*(n+2) - 1 - (label k).1, by omega⟩, ?_⟩
        rw [hcenter]
        change _ = 2 * (↑((n+2)*(n+2) - 1 - (label k).1) : ℤ) - K
        rw [Int.natCast_sub (by omega), Int.natCast_sub (by omega)]
        simp only [Nat.cast_one]
        omega
      · exact ⟨⟨(label k).1, hlt'⟩, (hcenter ⟨(label k).1, hlt'⟩).symm⟩
  · -- The paired boundary terms cancel on every line through the interior.
    obtain ⟨hr, hcol, hdiag, hanti⟩ := sq.lines
    have ht : ∑ j, top j = 2 * K - 2 := pattern.top K
    have hl : ∑ i, left i = 2 := pattern.left K
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply indexCases
      · simp [sumEnds, f, ht]
        ring
      · intro i
        simp [sumEnds, f, hr i]
      · simp [sumEnds, f, Finset.sum_neg_distrib, ht]
        ring
    · apply indexCases
      · simp [sumEnds, f, hl]
      · intro j
        simp [sumEnds, f, hcol j]
      · simp [sumEnds, f, Finset.sum_neg_distrib, hl]
        ring
    · simp [sumEnds, f, hdiag]
    · simp [sumEnds, f, hanti]

private def baseRanks : Fin 4 → Fin 4 → Fin 16 :=
  ![![15, 2, 1, 12], ![4, 9, 10, 7], ![8, 5, 6, 11], ![3, 14, 13, 0]]

private theorem square4 : Nonempty (CenteredSquare 4) := by
  let f : Fin 4 → Fin 4 → ℤ := fun i j => centered 16 (baseRanks i j).val
  refine ⟨⟨f, ?_, fun i j => ⟨baseRanks i j, rfl⟩, ?_⟩⟩
  · change ∀ p q : Fin 4 × Fin 4, f p.1 p.2 = f q.1 q.2 → p = q
    decide
  · unfold ZeroLines
    decide

private theorem exists_evenSquare (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    Nonempty (CenteredSquare n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h4 : n = 4
    · exact h4 ▸ square4
    have hmod : n % 2 = 0 := Nat.even_iff.mp he
    let m := n - 2
    have hm : m + 2 = n := by omega
    obtain ⟨sq⟩ := ih m (by omega) (by omega) (Nat.even_iff.mpr (by omega))
    obtain ⟨pattern⟩ := exists_pattern m (by omega) (Nat.even_iff.mpr (by omega))
    exact hm ▸ extendSquare (by omega) sq pattern

private theorem exists_centeredSquare (n : ℕ) (hn : 3 ≤ n) :
    Nonempty (CenteredSquare n) := by
  by_cases he : Even n
  · exact exists_evenSquare n (by have := Nat.even_iff.mp he; omega) he
  · exact exists_oddSquare n (Nat.not_even_iff_odd.mp he)
private theorem exists_primeAP (dickson : DicksonConjecture) (k : ℕ) :
    ∃ x d : ℕ, 0 < d ∧ ∀ i : Fin k, (x + i.val * d).Prime := by
  let d := k.factorial
  let a : Fin k → ℤ := fun _ => 1
  let b : Fin k → ℤ := fun i => (i.val : ℤ) * (d : ℤ)
  have slope_pos (i : Fin k) : 0 < a i := by simp [a]
  have admissible (p : ℕ) (hp : p.Prime) :
      ∃ t : ℤ, ¬ ((p : ℤ) ∣ ∏ i, (a i * t + b i)) := by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    -- For small primes use t = 1, since all offsets are multiples of p.
    -- For larger primes use t = d, giving d times each of 1 through k.
    by_cases hpk : p ≤ k
    · refine ⟨1, hpZ.not_dvd_finsetProd fun i _ hi => ?_⟩
      have hd : (p : ℤ) ∣ (d : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_factorial.mpr hpk)
      have hb : (p : ℤ) ∣ b i := dvd_mul_of_dvd_right hd _
      have : (p : ℤ) ∣ a i * 1 := by
        simpa only [add_sub_cancel_right] using dvd_sub hi hb
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa [a] using this))
    · refine ⟨(d : ℤ), hpZ.not_dvd_finsetProd fun i _ hi => ?_⟩
      have he : a i * (d : ℤ) + b i = (d : ℤ) * ((i.val : ℤ) + 1) := by
        simp [a, b]
        ring
      rw [he, hpZ.dvd_mul] at hi
      rcases hi with hd | hi
      · exact hpk (hp.dvd_factorial.mp (Int.natCast_dvd_natCast.mp hd))
      · have hi' : p ∣ i.val + 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hi)
        have := Nat.le_of_dvd (Nat.succ_pos _) hi'
        have := i.isLt
        omega
  obtain ⟨x, _, hx⟩ := (dickson k a b slope_pos admissible).nonempty
  refine ⟨x, d, Nat.factorial_pos k, fun i => ?_⟩
  have hcast : a i * (x : ℤ) + b i = ((x + i.val * d : ℕ) : ℤ) := by
    simp [a, b]
  simpa only [hcast, Int.toNat_natCast] using hx i

private theorem exists_magicProgression {n : ℕ} (sq : CenteredSquare n)
    (x d : ℕ) (hd : 0 < d) (hp : ∀ i : Fin (n * n), (x + i.val * d).Prime) :
    ∃ s, Attainable n s x := by
  classical
  let rank : Fin n × Fin n → Fin (n * n) := fun p =>
    Classical.choose (sq.ranks p.1 p.2)
  have hrank (i j) : sq.entry i j = centered (n * n) (rank (i,j)).val :=
    Classical.choose_spec (sq.ranks i j)
  have hbij : Function.Bijective rank := by
    apply (Fintype.bijective_iff_injective_and_card rank).mpr
    refine ⟨?_, by simp⟩
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    apply sq.distinct
    change sq.entry i j = sq.entry k l
    rw [hrank, hrank, he]
  let e := Equiv.ofBijective rank hbij
  let g : Fin n → Fin n → ℕ := fun i j => x + (e (i,j)).val * d
  have hline (r c : Fin n → Fin n) (h : ∑ i, sq.entry (r i) (c i) = 0) :
      2 * (↑(∑ i, g (r i) (c i)) : ℤ) =
        (n : ℤ) * (2 * x + ((n : ℤ) * n - 1) * d) := by
    have hpoint (i j) : 2 * (g i j : ℤ) =
        2 * x + ((n : ℤ) * n - 1) * d + sq.entry i j * d := by
      rw [hrank]
      change 2 * (↑(x + (rank (i,j)).val * d) : ℤ) = _
      push_cast
      unfold centered
      push_cast
      ring
    push_cast
    rw [Finset.mul_sum]
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, h]
    simp
    ring
  obtain ⟨hrow, hcol, hdiag, hanti⟩ := sq.lines
  have hdiag' := hline id id hdiag
  refine ⟨∑ i, g i i, d, hd, hp, e, ?_⟩
  change HasMagicSum g _
  refine ⟨fun i => ?_, fun j => ?_, rfl, ?_⟩
  · have h := hline (fun _ => i) id (hrow i)
    change 2 * (↑(∑ j, g i j) : ℤ) = _ at h
    change 2 * (↑(∑ j, g j j) : ℤ) = _ at hdiag'
    omega
  · have h := hline id (fun _ => j) (hcol j)
    change 2 * (↑(∑ i, g i j) : ℤ) = _ at h
    change 2 * (↑(∑ i, g i i) : ℤ) = _ at hdiag'
    omega
  · have h := hline id Fin.rev hanti
    change 2 * (↑(∑ i, g i i.rev) : ℤ) = _ at h
    change 2 * (↑(∑ i, g i i) : ℤ) = _ at hdiag'
    omega

private theorem positive_of_attainable {n : ℕ} (hn : 0 < n)
    (hs : ∃ s x, Attainable n s x) : 0 < a n := by
  classical
  rw [a, if_neg (Nat.ne_of_gt hn), dif_pos hs]
  obtain ⟨d, _, hd, _⟩ := Nat.find_spec (Nat.find_spec hs)
  let zeroIndex : Fin (n * n) := ⟨0, Nat.mul_pos hn hn⟩
  exact Nat.Prime.pos (by simpa [zeroIndex] using hd zeroIndex)

end OMA.S_oeis_a269905

theorem OMA.solution : type_of% @OMA.S_oeis_a269905.main := by
  intro dickson n hn
  obtain ⟨sq⟩ := exists_centeredSquare n hn
  obtain ⟨x, d, hd, hp⟩ := exists_primeAP dickson (n * n)
  obtain ⟨s, hs⟩ := exists_magicProgression sq x d hd hp
  exact positive_of_attainable (by omega) ⟨s, x, hs⟩
