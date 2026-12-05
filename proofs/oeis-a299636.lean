import OMAStatements.S_oeis_a299636



namespace Complementary
open OMA.S_oeis_a299636

private lemma put_bit (m n j : ℕ) : (put m n).testBit j = true ↔ m.testBit j = true ∨ n=j := by
  simp [put,Nat.shiftLeft_eq,Nat.testBit_two_pow]

private lemma occupied_bit (s : Round) (j : ℕ) :
    (occupied s).testBit j = true ↔ s.as.testBit j = true ∨ s.bs.testBit j = true ∨ s.cs.testBit j = true := by
  simp [occupied,or_assoc]

private lemma scan_spec (mask fuel lo : ℕ) (h : mask.testBit (lo+fuel)=false) :
    lo ≤ scan mask fuel lo ∧ mask.testBit (scan mask fuel lo)=false ∧
      ∀ j, lo ≤ j → j<scan mask fuel lo → mask.testBit j=true := by
  induction fuel generalizing lo with
  | zero => simp only [scan]; exact ⟨le_rfl,by simpa using h,fun _ _ _ ↦ by omega⟩
  | succ f ih =>
    cases h₀ : mask.testBit lo with
    | false => simp [scan,h₀]; omega
    | true =>
      have hh := ih (lo+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
      simp only [scan,h₀,if_true]
      exact ⟨by omega,hh.2.1,fun j hj hk ↦ by
        by_cases h' : j=lo
        · simpa [h'] using h₀
        · exact hh.2.2 j (by omega) hk⟩

private lemma firstFree_spec (m lo : ℕ) :
    lo ≤ firstFree m lo ∧ m.testBit (firstFree m lo)=false ∧
      ∀ j, lo ≤ j → j<firstFree m lo → m.testBit j=true := by
  apply scan_spec
  apply Nat.testBit_lt_two_pow
  exact (Nat.lt_log2_self (n := m)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma firstFree_le {m lo j : ℕ} (hle : lo ≤ j) (hj : m.testBit j=false) :
    firstFree m lo ≤ j := by
  by_contra! hn
  have := (firstFree_spec m lo).2.2 j hle hn
  simp_all

private structure Good (s : Round) : Prop where
  bpos : 0 < s.b
  apos : 0 < s.a
  aBound : s.a < 2*s.b
  cEq : s.c = s.a+s.b
  aTop : ∀ j, s.as.testBit j=true → j ≤ s.a
  bTop : ∀ j, s.bs.testBit j=true → j ≤ s.b
  cTop : ∀ j, s.cs.testBit j=true → j ≤ s.c
  cSep : ∀ j, s.cs.testBit j=true → s.cs.testBit (j+1)=false
  cover : ∀ j, 0<j → j ≤ s.b → (occupied s).testBit j=true

private theorem initial : Good (prefixRound 0) := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · intro j hj
    change (2^1:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^2:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^3:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^3:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    subst j; decide
  · intro j hj hl
    change j ≤ 2 at hl; interval_cases j <;> decide

private lemma bounds {s : Round} (hs : Good s) :
    2*s.b ≤ (advance s).a ∧ (advance s).a ≤ 2*s.b+1 ∧ s.b < (advance s).b := by
  let x := 2*s.b
  have ha := (firstFree_spec (occupied s) x).1
  have hb := (firstFree_spec (put (occupied s) (firstFree (occupied s) x)) (s.b+1)).1
  change x ≤ firstFree (occupied s) x ∧ firstFree (occupied s) x ≤ x+1 ∧ _
  refine ⟨ha,?_,hb⟩
  by_cases h : (occupied s).testBit x=true
  · apply firstFree_le (by omega)
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain h₀|h₀|h₀ := (occupied_bit _ _).1 h
    · have := hs.aTop _ h₀; dsimp [x] at this; have := hs.aBound; omega
    · have := hs.bTop _ h₀; dsimp [x] at this; have := hs.bpos; omega
    obtain h₁|h₁|h₁ := (occupied_bit _ _).1 hh
    · have := hs.aTop _ h₁; dsimp [x] at this; have := hs.aBound; omega
    · have := hs.bTop _ h₁; dsimp [x] at this; omega
    have := hs.cSep _ h₀; simp_all
  · exact (firstFree_le (le_refl x) (Bool.eq_false_iff.mpr h)).trans (by omega)

private lemma advanceGood {s : Round} (hs : Good s) : Good (advance s) := by
  obtain ⟨ha,ha',hb⟩ := bounds hs
  have hA : s.a < (advance s).a := hs.aBound.trans_le ha
  have hC : s.c+2 ≤ (advance s).c := by
    change s.c+2 ≤ (advance s).a+(advance s).b
    have := hs.cEq; omega
  refine ⟨by omega,by omega,by omega,rfl,?_,?_,?_,?_,?_⟩
  · intro j hj
    obtain h|h := (put_bit _ _ _).mp hj
    · exact (hs.aTop _ h).trans hA.le
    · exact le_of_eq h.symm
  · intro j hj
    obtain h|h := (put_bit _ _ _).mp hj
    · exact (hs.bTop _ h).trans hb.le
    · exact le_of_eq h.symm
  · intro j hj
    obtain h|h := (put_bit _ _ _).mp hj
    · have := hs.cTop _ h; omega
    · exact le_of_eq h.symm
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain h|h := (put_bit _ _ _).mp hj <;> obtain h'|h' := (put_bit _ _ _).mp hh
    · have := hs.cSep _ h; simp_all
    · change (advance s).c = j+1 at h'
      have := hs.cTop _ h; omega
    · change (advance s).c = j at h
      have := hs.cTop _ h'; omega
    · change (advance s).c = j at h
      change (advance s).c = j+1 at h'
      omega
  · intro j hj hle
    rw [occupied_bit]
    change (put s.as (advance s).a).testBit j=true ∨ (put s.bs (advance s).b).testBit j=true ∨ (put s.cs (advance s).c).testBit j=true
    simp only [put_bit]
    by_cases h₁ : j ≤ s.b
    · have := (occupied_bit s j).1 (hs.cover _ hj h₁); tauto
    by_cases h₂ : j=(advance s).b
    · tauto
    have h := (firstFree_spec (put (occupied s) (advance s).a) (s.b+1)).2.2 j (by omega) (by exact lt_of_le_of_ne hle h₂)
    rw [put_bit,occupied_bit] at h
    tauto

private lemma good (n : ℕ) : Good (prefixRound n) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact advanceGood ih

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private abbrev a (n : ℕ) := (prefixRound n).a
private abbrev b (n : ℕ) := (prefixRound n).b
private abbrev c (n : ℕ) := (prefixRound n).c

private theorem stepA (n : ℕ) : 2*b n ≤ a (n+1) ∧ a (n+1) ≤ 2*b n+1 :=
  ⟨(bounds (good n)).1,(bounds (good n)).2.1⟩
private theorem monoB : StrictMono b := strictMono_nat_of_lt_succ (fun n ↦ (bounds (good n)).2.2)
private theorem monoA : StrictMono a := strictMono_nat_of_lt_succ
  (fun n ↦ (good n).aBound.trans_le (stepA n).1)
private theorem monoC : StrictMono c := strictMono_nat_of_lt_succ (fun n ↦ by
  have h := monoA (Nat.lt_succ_self n)
  have g := monoB (Nat.lt_succ_self n)
  exact (good n).cEq.trans_lt (show a n+b n < a (n+1)+b (n+1) from add_lt_add h g))

private theorem boundsC (n : ℕ) : 3*b n < c (n+1) ∧ c (n+1) < 3*b (n+1) := by
  have h := stepA n
  have hb : b n < b (n+1) := monoB (Nat.lt_succ_self n)
  change 3*b n < a (n+1)+b (n+1) ∧ a (n+1)+b (n+1)<3*b (n+1)
  omega

private def Exclusive (s : Round) : Prop := ∀ j,
    ¬(s.as.testBit j=true ∧ s.bs.testBit j=true) ∧
    ¬(s.as.testBit j=true ∧ s.cs.testBit j=true) ∧
    ¬(s.bs.testBit j=true ∧ s.cs.testBit j=true)

private theorem exclusive (n : ℕ) : Exclusive (prefixRound n) := by
  induction n with
  | zero =>
    intro j
    change ¬((2^1 : ℕ).testBit j=true ∧ (2^2 : ℕ).testBit j=true) ∧
      ¬((2^1 : ℕ).testBit j=true ∧ (2^3 : ℕ).testBit j=true) ∧
      ¬((2^2 : ℕ).testBit j=true ∧ (2^3 : ℕ).testBit j=true)
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]; omega
  | succ n ih =>
    let s := prefixRound n
    let t := advance s
    have hga := firstFree_spec (occupied s) (2*s.b)
    have hgb := firstFree_spec (put (occupied s) t.a) (s.b+1)
    have hA : ¬(occupied s).testBit t.a = true := by simp [t,advance,hga.2.1]
    have hB : ¬(put (occupied s) t.a).testBit t.b = true := by exact Bool.eq_false_iff.mp hgb.2.1
    rw [put_bit,occupied_bit] at hB
    rw [occupied_bit] at hA
    have h : Good s := good n
    have hg := bounds h
    have hAB : t.a ≠ t.b := fun he ↦ hB (.inr he)
    have hTA : s.a<t.a := h.aBound.trans_le hg.1
    have hTB : s.b<t.b := hg.2.2
    have hcs : s.c < t.c := monoC (Nat.lt_succ_self n)
    have hCA : t.a < t.c := by change t.a<t.a+t.b; omega
    have hCB : t.b < t.c := by change t.b<t.a+t.b; omega
    have hOldC : ¬s.as.testBit t.c=true ∧ ¬s.bs.testBit t.c=true ∧ ¬s.cs.testBit t.c=true := by
      exact ⟨fun e ↦ (by have := h.aTop _ e; omega),fun e ↦ (by have := h.bTop _ e; omega),
        fun e ↦ (by have := h.cTop _ e; omega)⟩
    intro j
    change ¬((put s.as t.a).testBit j=true ∧ (put s.bs t.b).testBit j=true) ∧
      ¬((put s.as t.a).testBit j=true ∧ (put s.cs t.c).testBit j=true) ∧
      ¬((put s.bs t.b).testBit j=true ∧ (put s.cs t.c).testBit j=true)
    simp only [put_bit]
    have hi := ih j
    change ¬(s.as.testBit j=true ∧ s.bs.testBit j=true) ∧
      ¬(s.as.testBit j=true ∧ s.cs.testBit j=true) ∧
      ¬(s.bs.testBit j=true ∧ s.cs.testBit j=true) at hi
    by_cases e : t.a=j
    · subst j; simp_all +arith; omega
    by_cases e' : t.b=j
    · subst j; simp_all +arith; omega
    by_cases e'' : t.c=j
    · subst j; simp_all +arith
    tauto

private theorem prefixMask (f mask : Round → ℕ) (h₀ : ∀ j, (mask (prefixRound 0)).testBit j=true ↔ f (prefixRound 0)=j)
    (h₁ : ∀ s j, (mask (advance s)).testBit j=true ↔ (mask s).testBit j=true ∨ f (advance s)=j)
    (n j : ℕ) : (mask (prefixRound n)).testBit j=true ↔ ∃ i ≤ n, f (prefixRound i)=j := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    change (mask (advance (prefixRound n))).testBit j=true ↔ _
    rw [h₁,ih]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n+1,le_rfl,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases hl : i ≤ n
      · exact .inl ⟨i,hl,e⟩
      · have : i=n+1 := by omega
        subst i; exact .inr e

private lemma seenA (n j : ℕ) : (prefixRound n).as.testBit j=true ↔ ∃ i ≤ n, a i=j := by
  apply prefixMask Round.a Round.as
  · intro k
    change (2^1:ℕ).testBit k=true ↔ 1=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ put_bit _ _ _

private lemma seenB (n j : ℕ) : (prefixRound n).bs.testBit j=true ↔ ∃ i ≤ n, b i=j := by
  apply prefixMask Round.b Round.bs
  · intro k
    change (2^2:ℕ).testBit k=true ↔ 2=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ put_bit _ _ _

private lemma seenC (n j : ℕ) : (prefixRound n).cs.testBit j=true ↔ ∃ i ≤ n, c i=j := by
  apply prefixMask Round.c Round.cs
  · intro k
    change (2^3:ℕ).testBit k=true ↔ 3=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ put_bit _ _ _

private lemma index_le {f : ℕ → ℕ} (hf : StrictMono f) (j : ℕ) : j ≤ f j := by
  induction j with
  | zero => omega
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self j)))

private lemma mask_all {f : ℕ → ℕ} (hf : StrictMono f) (j : ℕ) :
    (∃ i ≤ j, f i=j) ↔ ∃ i, f i=j := by
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,h⟩; exact ⟨i,h ▸ index_le hf i,h⟩

private lemma partition (j : ℕ) (hj : 0<j) :
    let A := ∃ i, a i=j
    let B := ∃ i, b i=j
    let C := ∃ i, c i=j
    (A ∨ B ∨ C) ∧ ¬(A ∧ B) ∧ ¬(A ∧ C) ∧ ¬(B ∧ C) := by
  have h := (good j).cover j hj (index_le monoB j)
  have hh := exclusive j j
  change ¬((prefixRound j).as.testBit j=true ∧ (prefixRound j).bs.testBit j=true) ∧
    ¬((prefixRound j).as.testBit j=true ∧ (prefixRound j).cs.testBit j=true) ∧
    ¬((prefixRound j).bs.testBit j=true ∧ (prefixRound j).cs.testBit j=true) at hh
  rw [occupied_bit] at h
  simp only [seenA,seenB,seenC,mask_all monoA,mask_all monoB,mask_all monoC] at h hh
  exact ⟨h,hh⟩

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private noncomputable def count (f : ℕ → ℕ) (hf : StrictMono f) (x : ℕ) : ℕ :=
  Nat.find (show ∃ n, x<f n from ⟨x+1, (Nat.lt_succ_self _).trans_le (index_le hf _)⟩)

private lemma count_spec {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) : x < f (count f hf x) := by
  unfold count; apply Nat.find_spec (p := fun n ↦ x < f n)
private lemma lt_count {f : ℕ → ℕ} (hf : StrictMono f) (x i : ℕ) :
    i < count f hf x ↔ f i ≤ x := by
  constructor
  · exact fun h ↦ Nat.le_of_not_gt (Nat.find_min (p := fun n ↦ x < f n) _ h)
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) ((count_spec hf x).trans_le (hf.monotone h'))

open Classical in
private lemma count_succ {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) :
    count f hf (x+1) = count f hf x + (if ∃ i, f i=x+1 then 1 else 0) := by
  classical
  have h := count_spec hf x
  have h₁ : count f hf x ≤ count f hf (x+1) := by
    by_contra! H
    have := (lt_count hf _ _).1 H
    have hh := count_spec hf (x+1)
    omega
  have h₂ : count f hf (x+1) ≤ count f hf x+1 := by
    by_contra! H
    have := (lt_count hf _ _).1 H
    have h' : f (count f hf x) < f (count f hf x+1) := hf (by omega)
    omega
  split_ifs with he
  · obtain ⟨i,hi⟩ := he
    have l : i < count f hf (x+1) := (lt_count hf _ _).2 hi.le
    have r : ¬ i < count f hf x := fun hn ↦ by have := (lt_count hf _ _).1 hn; omega
    omega
  · by_contra! h'
    have l : count f hf x < count f hf (x+1) := by omega
    have hh := (lt_count hf _ _).1 l
    exact he ⟨count f hf x,by omega⟩

private theorem positiveCount {f : ℕ → ℕ} (hf : StrictMono f) (h : 0<f 0) : count f hf 0=0 := by
  by_contra! he
  have hh := (lt_count hf 0 0).1 (by omega : 0 < count f hf 0)
  omega

private noncomputable abbrev A := count a monoA
private noncomputable abbrev B := count b monoB
private noncomputable abbrev C := count c monoC

private theorem sum_count (x : ℕ) : A x + B x + C x=x := by
  classical
  induction x with
  | zero => simp only [A,B,C,positiveCount monoA (by decide),positiveCount monoB (by decide),positiveCount monoC (by decide)]
  | succ x ih =>
    have hh := partition (x+1) (by omega)
    dsimp only at hh
    dsimp only [A,B,C] at ih ⊢
    rw [count_succ monoA,count_succ monoB,count_succ monoC]
    split_ifs <;> first | omega | tauto

private theorem countA (x : ℕ) : B (x/2) ≤ A x ∧ A x ≤ B (x/2)+1 := by
  have hba (i : ℕ) : a i ≤ 2*b i := (good i).aBound.le
  constructor
  · by_contra! hn
    have h := (lt_count monoB _ _).1 hn
    have h' := count_spec monoA x
    have hh := hba (A x)
    change x < a (A x) at h'
    omega
  · by_contra! hn
    have h := (lt_count monoA _ _).1 hn
    have h' := count_spec monoB (x/2)
    have hh := (stepA (B (x/2))).1
    change x/2 < b (B (x/2)) at h'
    omega

private theorem countC (x : ℕ) : B (x/3) ≤ C x ∧ C x ≤ B (x/3)+1 := by
  have hbc (i : ℕ) : c i ≤ 3*b i := by
    cases i with
    | zero => decide
    | succ i => exact (boundsC i).2.le
  constructor
  · by_contra! hn
    have h := (lt_count monoB _ _).1 hn
    have h' := count_spec monoC x
    have hh := hbc (C x)
    change x < c (C x) at h'
    omega
  · by_contra! hn
    have h := (lt_count monoC _ _).1 hn
    have h' := count_spec monoB (x/3)
    have hh := (boundsC (B (x/3))).1
    change x/3 < b (B (x/3)) at h'
    omega

private theorem integer_error (x : ℕ) :
    B x+B (x/2)+B (x/3) ≤ x ∧ x ≤ B x+B (x/2)+B (x/3)+2 := by
  have := sum_count x; have := countA x; have := countC x; omega

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private noncomputable def Q (x : ℝ) := (B ⌊x⌋₊:ℝ) - 6*x/11

private lemma Q_measurable : Measurable Q :=
  ((measurable_from_nat (f := fun n ↦ (B n:ℝ))).comp Nat.measurable_floor).sub (by fun_prop)

private lemma Q_small (x : ℝ) (hx : x<1) : Q x = -6*x/11 := by
  have h := Nat.floor_eq_zero.mpr hx
  simp [Q,h,B,positiveCount monoB (by decide)]; ring

private lemma Q_scale (x : ℝ) (hx : 0 ≤ x) :
    -3 ≤ Q x+Q (x/2)+Q (x/3) ∧ Q x+Q (x/2)+Q (x/3) ≤ 0 := by
  simp only [Q, Nat.floor_div_ofNat]
  have h := integer_error ⌊x⌋₊
  have hl : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le hx
  have hu : x < (⌊x⌋₊:ℝ)+1 := Nat.lt_floor_add_one x
  have h₁ : (B ⌊x⌋₊:ℝ)+B (⌊x⌋₊/2)+B (⌊x⌋₊/3) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast h.1
  have h₂ : (⌊x⌋₊:ℝ) ≤ (B ⌊x⌋₊:ℝ)+B (⌊x⌋₊/2)+B (⌊x⌋₊/3)+2 := by exact_mod_cast h.2
  constructor <;> linarith

private theorem two_sided (hu : ¬∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |Q x| ≤ M) :
    (∀ K : ℤ, ∃ n : ℕ, 6*(b n:ℤ)-11*n < -K) ∧
    (∀ K : ℤ, ∃ n : ℕ, K < 6*(b n:ℤ)-11*n) := by
  constructor
  · intro K; by_contra! hb
    have ub (x : ℝ) (hx : 0 ≤ x) : Q x ≤ |(K:ℝ)/11|+1 := by
      let j := B ⌊x⌋₊
      by_cases hj : j=0
      · unfold Q; change (j:ℝ)-6*x/11 ≤ _
        rw [hj]; norm_num; linarith [abs_nonneg ((K:ℝ)/11)]
      have hle : b (j-1) ≤ ⌊x⌋₊ := (lt_count monoB _ _).1 (by change j-1<j; omega)
      have h := hb (j-1)
      have hb' : -(K:ℝ) ≤ 6*(b (j-1):ℝ)-11*((j-1:ℕ):ℝ) := by exact_mod_cast h
      have hle' : (b (j-1):ℝ) ≤ x := (by exact_mod_cast hle : (b (j-1):ℝ) ≤ (⌊x⌋₊:ℝ)).trans (Nat.floor_le hx)
      rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at hb'
      change (j:ℝ)-6*x/11 ≤ _
      linarith [le_abs_self ((K:ℝ)/11)]
    apply hu
    refine ⟨3+2*(|(K:ℝ)/11|+1),fun x hx ↦ abs_le.mpr ⟨?_,?_⟩⟩
    · have h := (Q_scale x hx).1
      have h₁ := ub (x/2) (by positivity)
      have h₂ := ub (x/3) (by positivity)
      linarith
    · linarith [ub x hx,abs_nonneg ((K:ℝ)/11)]
  · intro K; by_contra! hb
    have lb (x : ℝ) (hx : 0 ≤ x) : -(K:ℝ)/11-1 ≤ Q x := by
      let j := B ⌊x⌋₊
      have hle : ⌊x⌋₊ < b j := count_spec monoB _
      have hle' : x < (b j:ℝ) := (Nat.floor_lt hx).mp hle
      have hb' : 6*(b j:ℝ)-11*(j:ℝ) ≤ (K:ℝ) := by exact_mod_cast hb j
      change _ ≤ (j:ℝ)-6*x/11
      linarith
    apply hu
    refine ⟨3+2*(|-(K:ℝ)/11-1|),fun x hx ↦ abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [lb x hx,neg_abs_le (-(K:ℝ)/11-1),abs_nonneg (-(K:ℝ)/11-1)]
    · have h := (Q_scale x hx).2
      have h₁ := lb (x/2) (by positivity)
      have h₂ := lb (x/3) (by positivity)
      linarith [neg_abs_le (-(K:ℝ)/11-1)]

end Complementary


namespace Complementary
open MeasureTheory Set

private noncomputable def windowIntegrand (Q : ℝ → ℝ) (T d : ℝ) (s : ℂ) (v : ℝ) : ℂ :=
  (Q (T*v/d) : ℂ) * (v : ℂ)^(-s-1)

private theorem window_scale (Q : ℝ → ℝ) (T d : ℝ) (s : ℂ) (hd : 0 < d) :
    (∫ v in Ioi d, windowIntegrand Q T d s v) =
      (d : ℂ)^(-s) * ∫ v in Ioi (1 : ℝ), windowIntegrand Q T 1 s v := by
  have scale := integral_comp_mul_left_Ioi' (windowIntegrand Q T d s) 1 hd
  rw [mul_one] at scale
  rw [← scale]
  have point : ∀ v ∈ Ioi (1:ℝ), windowIntegrand Q T d s (d*v) =
      (d:ℂ)^(-s-1) * windowIntegrand Q T 1 s v := by
    intro v hv
    have hv' : 0 ≤ v := by have := mem_Ioi.mp hv; linarith
    simp only [windowIntegrand, div_one, Complex.ofReal_mul]
    rw [show T*(d*v)/d=T*v by field_simp, Complex.mul_cpow_ofReal_nonneg hd.le hv']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi point, integral_const_mul,
      ← Complex.coe_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  calc
    (d:ℂ) * (d:ℂ)^(-s-1) = (d:ℂ)^((1:ℂ)+(-s-1)) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hd.ne'), Complex.cpow_one]
    _ = _ := by congr 1; ring


theorem discrepancy_window_bound (Q : ℝ → ℝ) (T : ℝ) (s : ℂ)
    (hT : 0 < T) (hs : 0 < s.re) (hm : Measurable Q)
    (hQ : ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |Q x| ≤ M)
    (hH : ∀ x : ℝ, 0 < x → |Q x + Q (x/2) + Q (x/3)| ≤ 3)
    (hz : 1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) = 0) :
    ‖(∫ v in (1:ℝ)..2, (Q (T*v/2):ℂ)*(v:ℂ)^(-s-1)) +
      (∫ v in (1:ℝ)..3, (Q (T*v/3):ℂ)*(v:ℂ)^(-s-1))‖ ≤ 3/s.re := by
  obtain ⟨M,hM⟩ := hQ
  have he : (-s-1).re < -1 := by simp; linarith
  have hint (d : ℝ) (hd : 0 < d) : IntegrableOn (windowIntegrand Q T d s) (Ioi (1:ℝ)) := by
    apply (integrableOn_Ioi_cpow_of_lt he (by norm_num : (0:ℝ)<1)).bdd_mul (c:=M)
    · exact (Complex.measurable_ofReal.comp (hm.comp (measurable_const.mul measurable_id |>.div_const d))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
      have hv' : 0 ≤ v := by have := mem_Ioi.mp hv; linarith
      simpa using hM (T*v/d) (div_nonneg (mul_nonneg hT.le hv') hd.le)
  let I (d a : ℝ) := ∫ v in Ioi a, windowIntegrand Q T d s v
  have h2 := window_scale Q T 2 s (by norm_num)
  have h3 := window_scale Q T 3 s (by norm_num)
  change I 2 2 = (2:ℂ)^(-s) * I 1 1 at h2
  change I 3 3 = (3:ℂ)^(-s) * I 1 1 at h3
  have zero : I 1 1 + I 2 2 + I 3 3 = 0 := by
    rw [h2,h3]
    linear_combination (I 1 1) * hz
  change ‖(∫ v in (1:ℝ)..2, windowIntegrand Q T 2 s v) +
    (∫ v in (1:ℝ)..3, windowIntegrand Q T 3 s v)‖ ≤ _
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (hint 2 (by norm_num)) (by norm_num : (1:ℝ)≤2),
      ← intervalIntegral.integral_Ioi_sub_Ioi (hint 3 (by norm_num)) (by norm_num : (1:ℝ)≤3)]
  change ‖(I 2 1-I 2 2)+(I 3 1-I 3 3)‖ ≤ _
  rw [show (I 2 1-I 2 2)+(I 3 1-I 3 3)=I 1 1+I 2 1+I 3 1 by linear_combination -zero]
  dsimp only [I]
  have pair : IntegrableOn (fun v => windowIntegrand Q T 1 s v + windowIntegrand Q T 2 s v) (Ioi (1:ℝ)) :=
    (hint 1 (by norm_num)).add (hint 2 (by norm_num))
  rw [← integral_add (hint 1 (by norm_num)) (hint 2 (by norm_num)), ← integral_add pair (hint 3 (by norm_num))]
  calc
    _ ≤ ∫ v in Ioi (1:ℝ), 3*v^(-s.re-1) := by
      apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) (by norm_num : (0:ℝ)<1)).const_mul 3)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
      have hv' : 0 < v := by have := mem_Ioi.mp hv; linarith
      simp only [windowIntegrand, div_one, ← add_mul, ← Complex.ofReal_add, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hv',
        Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (hH _ (mul_pos hT hv')) (Real.rpow_nonneg hv'.le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) (by norm_num : (0:ℝ)<1)]
      simp; ring

end Complementary


namespace Complementary
open Complex Finset

private abbrev QQ := ℚ × ℚ
private def cc (u : QQ) : ℂ := ⟨u.1,u.2⟩
private def qmul (u v : QQ) : QQ := (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
private def qt (u : QQ) : ℕ → QQ × QQ
  | 0 => ((1,0),(0,0))
  | n+1 =>
    let (y,s) := qt u n
    let v := qmul y u
    ((v.1/(n+1),v.2/(n+1)),(s.1+y.1,s.2+y.2))

private lemma qt_spec (u : QQ) (n : ℕ) :
    cc (qt u n).1=(cc u)^n/n.factorial ∧
    cc (qt u n).2=∑ i ∈ range n, (cc u)^i/i.factorial := by
  induction n with
  | zero => constructor <;> apply Complex.ext <;> norm_num [qt,cc]
  | succ n ih =>
    obtain ⟨hp,hs⟩ := ih
    have hm : cc (qt u (n+1)).1 = cc ((qt u n).1) * cc u / (n+1) := by
      rw [show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by simp]
      apply Complex.ext
      · rw [Complex.div_natCast_re,Complex.mul_re]; dsimp [qt,cc,qmul]; push_cast; ring
      · rw [Complex.div_natCast_im,Complex.mul_im]; dsimp [qt,cc,qmul]; push_cast; ring
    have ha : cc (qt u (n+1)).2 = cc ((qt u n).2) + cc ((qt u n).1) := by
      apply Complex.ext <;> simp [qt,cc]
    rw [hm,ha,hp,hs,Finset.sum_range_succ,pow_succ,Nat.factorial_succ]
    push_cast
    constructor
    · field_simp
    · rfl

private noncomputable def z0 : ℂ := 0.73323483 + 13.97439287*I
private def zl (l m : ℚ) : QQ := (-(73323483/100000000)*l, -(1397439287/100000000)*l + m*(3141592654/1000000000))
private def u2 := zl (693147181/1000000000) 3
private def u3 := zl (1098612289/1000000000) 5
private noncomputable def lc2 : ℝ := 693147181/1000000000
private noncomputable def lc3 : ℝ := 1098612289/1000000000

private lemma z0_spec : z0.re=0.73323483 ∧ z0.im=13.97439287 := by norm_num [z0,Complex.mul_re,Complex.mul_im]
private lemma z0_norm : ‖z0‖ ≤ 15 := (norm_le_abs_re_add_abs_im _).trans (by rw [z0_spec.1,z0_spec.2]; norm_num)

private lemma q_norm (u : QQ) (h : |u.1| + |u.2| ≤ 2) : ‖cc u‖ ≤ 2 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  change |(u.1:ℝ)|+|(u.2:ℝ)| ≤ 2
  exact_mod_cast h

private lemma exp_q (u : QQ) (hu : |u.1|+|u.2| ≤ 2) :
    ‖exp (cc u)-cc (qt u 16).2‖ ≤ 1/100000000 := by
  rw [(qt_spec u 16).2]
  have h := q_norm u hu
  have hh := Complex.exp_bound' (x := cc u) (n := 16) (by norm_num; linarith)
  apply hh.trans
  have ht := pow_le_pow_left₀ (norm_nonneg _) h 16
  norm_num [Nat.factorial] at *; linarith

private lemma residual_q :
    ‖1 - cc (qt u2 16).2 - cc (qt u3 16).2‖ ≤ 1/100000000 := by
  have h : |1-((qt u2 16).2).1-((qt u3 16).2).1| +
      |0-((qt u2 16).2).2-((qt u3 16).2).2| ≤ 1/100000000 := by decide +kernel
  apply (norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,cc]
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  linarith

private lemma zl_close (l l' : ℝ) (m : ℕ) (u : QQ)
    (hu : cc u = -l' * z0 + m * ((3141592654/1000000000 : ℂ)*I))
    (hl : |l-l'| ≤ 1/1000000000) (hm : m≤5) :
    ‖(- (l:ℂ) * z0 + m * ((Real.pi:ℂ)*I)) - cc u‖ ≤ 1/40000000 := by
  have hp : |Real.pi - 3141592654/1000000000| ≤ 1/1000000000 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  have H : (- (l:ℂ)*z0 + m*((Real.pi:ℂ)*I)) - cc u =
      -((l-l':ℝ):ℂ)*z0 + (m:ℂ)*((↑(Real.pi-3141592654/1000000000):ℂ)*I) := by
    rw [hu]; push_cast; ring
  rw [H]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,Complex.norm_I,mul_one]
  have hm' : (m:ℝ) ≤ 5 := by exact_mod_cast hm
  nlinarith [mul_le_mul hl z0_norm (norm_nonneg z0) (by norm_num : (0:ℝ) ≤ 1/1000000000),
    mul_le_mul hm' hp (abs_nonneg (Real.pi-3141592654/1000000000)) (by norm_num : (0:ℝ) ≤ 5)]

private noncomputable def phase (l : ℝ) (z : ℂ) := exp (-(l:ℂ)*z)

private lemma phase_approx (l : ℝ) (m : ℕ) (u : QQ) (oddM : (-1:ℂ)^m = -1)
    (hu : |u.1| + |u.2| ≤ 2) (hre : u.1 ≤ 0)
    (h : ‖(-(l:ℂ)*z0 + m*((Real.pi:ℂ)*I)) - cc u‖ ≤ 1/40000000) :
    ‖phase l z0 + cc (qt u 16).2‖ ≤ 1/10000000 := by
  let d := (-(l:ℂ)*z0 + m*((Real.pi:ℂ)*I))-cc u
  have hd : ‖d‖ ≤ 1/40000000 := h
  have he : ‖exp (cc u)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]; change (u.1:ℝ) ≤ 0; exact_mod_cast hre
  have he' := Complex.norm_exp_sub_one_le (x := d) (by linarith)
  have hident : exp (cc u)*exp d = - phase l z0 := by
    rw [← Complex.exp_add,show cc u+d=-(l:ℂ)*z0+m*((Real.pi:ℂ)*I) by dsimp[d];ring,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,oddM,phase,mul_neg_one]
  have heq : phase l z0 + cc (qt u 16).2 =
      -(exp (cc u)*(exp d-1)) -(exp (cc u)-cc (qt u 16).2) := by
    rw [mul_sub,hident]; ring
  rw [heq]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_mul]
  have hh := exp_q u hu
  nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (exp d-1))]

private noncomputable def pfun (z : ℂ) : ℂ := 1+phase (Real.log 2) z+phase (Real.log 3) z

private lemma residual : ‖pfun z0‖ ≤ 1/1000000 := by
  have h₂ := phase_approx (Real.log 2) 3 u2 (by norm_num) (by decide +kernel) (by decide +kernel) (by
    apply zl_close (Real.log 2) lc2 3 u2
    · apply Complex.ext <;> norm_num [cc,u2,zl,lc2,z0,Complex.mul_re,Complex.mul_im]
    · rw [abs_le]; dsimp [lc2]; constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
    · decide)
  have h₃ := phase_approx (Real.log 3) 5 u3 (by norm_num) (by decide +kernel) (by decide +kernel) (by
    apply zl_close (Real.log 3) lc3 5 u3
    · apply Complex.ext <;> norm_num [cc,u3,zl,lc3,z0,Complex.mul_re,Complex.mul_im]
    · rw [abs_le]; dsimp [lc3]; constructor <;> linarith [Real.log_three_lt_d9,Real.log_three_gt_d9]
    · decide)
  rw [show pfun z0 = (1-cc (qt u2 16).2-cc (qt u3 16).2) +
    (phase (Real.log 2) z0+cc (qt u2 16).2)+(phase (Real.log 3) z0+cc (qt u3 16).2) by unfold pfun; ring]
  apply (norm_add_le _ _).trans
  have hsum := norm_add_le (1-cc (qt u2 16).2-cc (qt u3 16).2) (phase (Real.log 2) z0+cc (qt u2 16).2)
  linarith [residual_q]

private lemma phase_norm {l : ℝ} (hl : 0 ≤ l) : ‖phase l z0‖ ≤ 1 := by
  rw [phase,Complex.norm_exp,Real.exp_le_one_iff]
  simp [Complex.neg_re,Complex.mul_re,z0_spec.1]
  positivity

private noncomputable def slope : ℂ :=
  -(Real.log 2:ℂ)*phase (Real.log 2) z0 - (Real.log 3:ℂ)*phase (Real.log 3) z0

private lemma slope_large : 1/2 ≤ ‖slope‖ := by
  have iden : (Real.log 3:ℂ) = slope + (Real.log 3:ℂ)*pfun z0 -
      ((Real.log 3:ℂ)-(Real.log 2:ℂ))*phase (Real.log 2) z0 := by
    dsimp [slope,pfun]; ring
  have h := norm_sub_le (slope + (Real.log 3:ℂ)*pfun z0) (((Real.log 3:ℂ)-(Real.log 2:ℂ))*phase (Real.log 2) z0)
  rw [← iden] at h
  have h' := norm_add_le slope ((Real.log 3:ℂ)*pfun z0)
  have A := Real.log_two_gt_d9; have B := Real.log_three_gt_d9
  have D := Real.log_three_lt_d9; have E := Real.log_two_lt_d9
  have hp := phase_norm (l := Real.log 2) (by linarith)
  simp only [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ Real.log 3 by linarith),
    abs_of_nonneg (show 0 ≤ Real.log 3-Real.log 2 by linarith)] at h h'
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ Real.log 3-Real.log 2 by linarith),
    mul_le_mul_of_nonneg_left residual (show 0 ≤ Real.log 3 by linarith)]

private lemma phase_remainder (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2) (h : ℂ)
    (hh : ‖h‖ = 1/100000) :
    ‖phase l (z0+h) - phase l z0 - (-(l:ℂ)*phase l z0)*h‖ ≤ (2/100000)^2 := by
  let q : ℂ := -(l:ℂ)*h
  have hq : ‖q‖ ≤ 2/100000 := by
    dsimp [q]; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,hh]; linarith
  have e := Complex.norm_exp_sub_one_sub_id_le (x := q) (by linarith)
  have iden : phase l (z0+h) - phase l z0 - (-(l:ℂ)*phase l z0)*h =
      phase l z0 * (Complex.exp q-1-q) := by dsimp [phase,q]; rw [mul_add,Complex.exp_add]; ring
  rw [iden,norm_mul]
  apply (mul_le_mul_of_nonneg_right (phase_norm hl) (norm_nonneg _)).trans
  rw [one_mul]
  exact e.trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)

private lemma boundary_large {z : ℂ} (hz : ‖z-z0‖ = 1/100000) : 1/500000 ≤ ‖pfun z‖ := by
  let h := z-z0
  let e (l : ℝ) := phase l (z0+h)-phase l z0-(-(l:ℂ)*phase l z0)*h
  have h₂ : ‖e (Real.log 2)‖ ≤ (2/100000)^2 := phase_remainder _ (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9]) h hz
  have h₃ : ‖e (Real.log 3)‖ ≤ (2/100000)^2 := phase_remainder _ (by linarith [Real.log_three_gt_d9]) (by linarith [Real.log_three_lt_d9]) h hz
  have iden : slope * h = pfun z - (pfun z0 + e (Real.log 2) + e (Real.log 3)) := by
    dsimp [slope,e,h,pfun]; rw [show z0+(z-z0)=z by ring]; ring
  have hn := norm_sub_le (pfun z) (pfun z0 + e (Real.log 2) + e (Real.log 3))
  rw [← iden,norm_mul,show ‖h‖=1/100000 from hz] at hn
  linarith [slope_large,residual,norm_add_le (pfun z0) (e (Real.log 2)),
    norm_add_le (pfun z0 + e (Real.log 2)) (e (Real.log 3))]

private theorem characteristic_root : ∃ s : ℂ,
    ‖s-(0.73323483+13.97439287*I)‖ ≤ 1/100000 ∧ 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)=0 := by
  suffices H : ∃ s : ℂ, ‖s-z0‖ ≤ 1/100000 ∧ pfun s=0 by
    obtain ⟨s,hs,hh⟩ := H
    refine ⟨s,hs,?_⟩
    rw [cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),cpow_def_of_ne_zero (by norm_num : (3:ℂ) ≠ 0)]
    have h₂ : Complex.log (2:ℂ) = (Real.log 2:ℂ) := by
      simp
    have h₃ : Complex.log (3:ℂ) = (Real.log 3:ℂ) := by
      simp
    rw [h₂,h₃]
    simpa [pfun,phase,mul_neg,neg_mul] using hh
  by_contra! h
  let r : ℝ := 1/100000
  have hr : 0<r := by norm_num [r]
  have hc : ∀ z ∈ closure (Metric.ball z0 r), pfun z ≠ 0 := by
    rw [closure_ball z0 hr.ne']; intro z hz
    exact h z (by simpa [Metric.mem_closedBall,dist_eq_norm,r] using hz)
  have hd : Differentiable ℂ pfun := by unfold pfun phase; fun_prop
  have hi : DifferentiableOn ℂ (fun z ↦ (pfun z)⁻¹) (closure (Metric.ball z0 r)) :=
    hd.differentiableOn.inv hc
  have hmax : ‖(pfun z0)⁻¹‖ ≤ 500000 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hi.diffContOnCl
    · intro z hz
      rw [frontier_ball z0 hr.ne',Metric.mem_sphere,dist_eq_norm] at hz
      have H := boundary_large hz
      rw [norm_inv,inv_le_comm₀ (by linarith : 0<‖pfun z‖) (by norm_num)]
      linarith
    · exact subset_closure (Metric.mem_ball_self hr)
  have hp := h z0 (by simp)
  rw [norm_inv,inv_le_comm₀ (norm_pos_iff.mpr hp) (by norm_num)] at hmax
  linarith [residual]

end Complementary


namespace Complementary
open Complex

private abbrev S : ℤ := 4294967296
private abbrev DEN : ℤ := 100000000
private abbrev ZR : ℤ := 173323483
private abbrev ZI : ℤ := 1397439287
private abbrev Zpair := ℤ × ℤ

private noncomputable def scaled (v : Zpair) : ℂ := ⟨(v.1:ℝ)/S,(v.2:ℝ)/S⟩

private def numericalStep (i : ℕ) (u : Zpair) : Zpair :=
  (u.1-(ZR*u.1-ZI*u.2)/(DEN*i),u.2-(ZR*u.2+ZI*u.1)/(DEN*i))

private theorem floor_error (a b : ℤ) (hb : 0<b) : |((a/b:ℤ):ℝ) - (a:ℝ)/b| ≤ 1 := by
  have h := Int.mul_ediv_add_emod a b
  have hn := Int.emod_nonneg a (by omega : b ≠ 0)
  have hl := Int.emod_lt_of_pos a hb
  have h₁ : ((b:ℝ)*(a/b:ℤ)+(a%b:ℤ)) = a := by exact_mod_cast h
  have h₂ : (0:ℝ) ≤ (a%b:ℤ) := by exact_mod_cast hn
  have h₃ : ((a%b:ℤ):ℝ)<b := by exact_mod_cast hl
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hlo : (a:ℝ)/b ≤ (a/b:ℤ)+1 := (div_le_iff₀ hb').mpr (by nlinarith)
  have hhi : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := (le_div_iff₀ hb').mpr (by nlinarith)
  rw [abs_le]; constructor <;> linarith

private lemma numerical_step_error (i : ℕ) (hi : 0 < i) (u : Zpair) :
    ‖scaled (numericalStep i u)-scaled u*(1-(z0+1)/(i:ℂ))‖ ≤ 2/(S:ℝ) := by
  let A := ZR*u.1-ZI*u.2
  let B := ZR*u.2+ZI*u.1
  let D := DEN*(i:ℤ)
  have hd : 0<D := by dsimp [D,DEN]; positivity
  have h₁ := floor_error A D hd
  have h₂ := floor_error B D hd
  have ii : (i:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hRe : (scaled (numericalStep i u)-scaled u*(1-(z0+1)/(i:ℂ))).re =
      -(((A/D:ℤ):ℝ)-(A:ℝ)/D)/(S:ℝ) := by
    simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,z0_spec.1,z0_spec.2]
    dsimp [scaled,numericalStep,A,B,D]; push_cast; field_simp; ring
  have hIm : (scaled (numericalStep i u)-scaled u*(1-(z0+1)/(i:ℂ))).im =
      -(((B/D:ℤ):ℝ)-(B:ℝ)/D)/(S:ℝ) := by
    simp only [Complex.sub_re,Complex.mul_im,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,z0_spec.1,z0_spec.2]
    dsimp [scaled,numericalStep,A,B,D]; push_cast; field_simp; ring
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [hRe,hIm,abs_div,abs_div,abs_neg,abs_neg]
  norm_num [S] at *; linarith

private noncomputable def weight (s : ℂ) (x : ℝ) := (x:ℂ)^(-s-1)
private lemma weight_one (s : ℂ) : weight s 1=1 := by simp [weight]

private lemma weight_mul (s : ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weight s (x*y)=weight s x*weight s y := by
  unfold weight
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hx hy]

private lemma weight_norm {s : ℂ} (hs : 0<s.re) {v : ℝ} (hv : 1 ≤ v) : ‖weight s v‖ ≤ 1 := by
  rw [weight,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hv (by simp; linarith)

private lemma small_weight (s : ℂ) (hs : ‖s+1‖ ≤ 16) (x : ℝ) (hx : 0≤x) (hx' : x ≤ 1/4096) :
    ‖weight s (1+x)-1‖ ≤ 32*x ∧ ‖weight s (1+x)-(1-(s+1)*(x:ℂ))‖ ≤ 272*x^2 := by
  let L := Real.log (1+x)
  have hp : 0<1+x := by linarith
  have hlog : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlog' : L ≤ x := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos hp]
  have hlog'' : x-L ≤ x^2 := by
    have h := Real.le_log_one_add_of_nonneg hx
    rw [div_le_iff₀ (by linarith : 0<x+2)] at h
    dsimp [L] at *
    nlinarith [mul_le_mul_of_nonneg_right hlog' hx,sq_nonneg x]
  let w : ℂ := -(s+1)*(L:ℂ)
  have hw : ‖w‖ ≤ 16*x := by
    dsimp [w]; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    exact mul_le_mul hs hlog' hlog (by norm_num)
  have he : weight s (1+x) = Complex.exp w := by
    rw [weight,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [← Complex.ofReal_log hp.le]
    congr 1; dsimp [w,L]; ring
  rw [he]
  refine ⟨(Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith),?_⟩
  have H := Complex.norm_exp_sub_one_sub_id_le (x := w) (by linarith)
  have iden : Complex.exp w - (1 - (s+1)*(x:ℂ)) =
      (Complex.exp w-1-w)+(s+1)*((x-L:ℝ):ℂ) := by dsimp [w]; push_cast; ring
  rw [iden]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ x-L)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2,mul_le_mul hs hlog'' (by linarith : 0≤x-L) (by norm_num : (0:ℝ)≤16)]

private lemma multiplier_norm (i : ℕ) (hi : 4096 ≤ i) : ‖1-(z0+1)/(i:ℂ)‖ ≤ 1 := by
  have I : (4096:ℝ) ≤ i := by exact_mod_cast hi
  have hn : ‖1-(z0+1)/(i:ℂ)‖^2 = (1-1.73323483/(i:ℝ))^2 + (-13.97439287/(i:ℝ))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,z0_spec.1,z0_spec.2]
    ring
  have h : (1-1.73323483/(i:ℝ))^2+(-13.97439287/(i:ℝ))^2≤1 := by
    have hz : (0:ℝ) < i := by linarith
    field_simp
    nlinarith
  nlinarith [norm_nonneg (1-(z0+1)/(i:ℂ))]

private abbrev approx (L : ℕ) : ℕ → Zpair
  | 0 => (S,0)
  | k+1 => numericalStep (L+k) (approx L k)

private lemma weights_error {s : ℂ} (hs : ‖s-z0‖ ≤ 1/100000) (L k : ℕ) (hL : 4096≤L) (hk : k≤8192) :
    ‖scaled (approx L k) - weight s (((L+k:ℕ):ℝ)/L)‖ ≤ k*(1/60000:ℝ) := by
  have sre : 0<s.re := by
    have := (abs_le.1 ((Complex.abs_re_le_norm (s-z0)).trans hs)).1
    rw [Complex.sub_re,z0_spec.1] at this; linarith
  have sN : ‖s+1‖ ≤ 16 := by
    have hh := norm_add_le (s-z0) (z0+1)
    rw [show s-z0+(z0+1)=s+1 by ring] at hh
    have H := Complex.norm_le_abs_re_add_abs_im (z0+1)
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,z0_spec.1,z0_spec.2] at H
    norm_num at H; linarith
  induction k with
  | zero =>
    simp [scaled,show (L:ℝ) ≠ 0 by exact_mod_cast (by omega : L ≠ 0),weight_one]
    exact sub_self (1:ℂ)
  | succ k ih =>
    let i := L+k
    let u := scaled (approx L k)
    let v := weight s ((i:ℝ)/L)
    let t := 1/(i:ℝ)
    have hi : 4096 ≤ i := by dsimp [i]; omega
    have hir : (4096:ℝ) ≤ i := by exact_mod_cast hi
    have hLr : (4096:ℝ) ≤ L := by exact_mod_cast hL
    have tpos : 0 ≤ t := by dsimp [t]; positivity
    have tmax : t ≤ 1/4096 := by dsimp [t]; gcongr
    have v1 : ‖v‖ ≤ 1 := weight_norm sre ((one_le_div (by linarith)).mpr (by dsimp [i]; push_cast; linarith))
    have wt := (small_weight s sN t tpos tmax).2
    have ho := numerical_step_error i (by omega) (approx L k)
    let m := 1-(z0+1)/(i:ℂ)
    have hm : ‖m‖ ≤ 1 := multiplier_norm i hi
    have hround : ‖m - (1-(s+1)*(t:ℂ))‖ ≤ 1/100000*t := by
      have iden : m - (1-(s+1)*(t:ℂ))=(s-z0)*(t:ℂ) := by dsimp [m,t]; push_cast; ring
      rw [iden,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg tpos]
      exact mul_le_mul_of_nonneg_right hs tpos
    have he : ‖m-weight s (1+t)‖ ≤ 1/100000*t+272*t^2 := by
      rw [norm_sub_rev] at wt
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hround wt)
    have Hv : weight s (((L+(k+1):ℕ):ℝ)/L)=v*weight s (1+t) := by
      rw [← weight_mul s (by positivity : 0 ≤ (i:ℝ)/L) (by linarith : 0≤1+t)]
      congr 1; dsimp [t,i]; push_cast; field_simp; ring
    rw [Hv]
    change ‖scaled (numericalStep i (approx L k))-v*weight s (1+t)‖ ≤ _
    have hi0 : ‖u-v‖ ≤ k*(1/60000:ℝ) := ih (by omega)
    have hw : ‖(u-v)*m‖ ≤ k*(1/60000:ℝ) := by
      rw [norm_mul]; simpa only [mul_one] using mul_le_mul hi0 hm (norm_nonneg _) (by positivity)
    have hz : ‖v*(m-weight s (1+t))‖ ≤ 1/100000*t+272*t^2 := by
      rw [norm_mul]; simpa only [one_mul] using mul_le_mul v1 he (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have eqn : scaled (numericalStep i (approx L k))-v*weight s (1+t) =
      (scaled (numericalStep i (approx L k))-u*m)+(u-v)*m+v*(m-weight s (1+t)) := by ring
    rw [eqn]
    have H := norm_add_le (scaled (numericalStep i (approx L k))-u*m) ((u-v)*m)
    have H' := norm_add_le ((scaled (numericalStep i (approx L k))-u*m)+(u-v)*m) (v*(m-weight s (1+t)))
    change ‖scaled (numericalStep i (approx L k))-u*m‖ ≤ _ at ho
    push_cast
    nlinarith [pow_le_pow_left₀ tpos tmax 2]

end Complementary


namespace Complementary
open OMA.S_oeis_a299636 Complex Set MeasureTheory Finset
open scoped Interval

private noncomputable def err (i : ℕ) : ℤ := 11*(B i:ℤ)-6*i-3

private lemma weight_cell {s : ℂ} (hs : ‖s-z0‖ ≤ 1/100000) {L k : ℕ} (hL : 4096 ≤ L) (hk : k ≤ 8192)
    (v : ℝ) (hv : (L+k:ℝ)/L ≤ v) (hv' : v ≤ (L+k+1:ℝ)/L) :
    ‖weight s v-scaled (approx L k)‖ ≤ 3/20 := by
  let i : ℕ := L+k
  have hi : 4096 ≤ i := by dsimp [i]; omega
  have hir : (4096:ℝ) ≤ i := by exact_mod_cast hi
  have hLr : (4096:ℝ) ≤ L := by exact_mod_cast hL
  have ip : (0:ℝ) < i := by linarith
  have Lp : (0:ℝ)<L := by linarith
  have vmin : (i:ℝ)/L ≤ v := by simpa [i] using hv
  have vmax : v ≤ ((i:ℝ)+1)/L := by simpa [i] using hv'
  let t := v*(L:ℝ)/i-1
  have t0 : 0 ≤ t := by
    dsimp [t]; rw [sub_nonneg,le_div_iff₀ ip]; linarith [(div_le_iff₀ Lp).1 vmin]
  have tmax : t ≤ 1/4096 := by
    have hh : t ≤ 1/(i:ℝ) := by
      dsimp [t]; rw [sub_le_iff_le_add]; apply (div_le_iff₀ ip).2
      field_simp; linarith [(le_div_iff₀ Lp).1 vmax]
    exact hh.trans (by gcongr)
  have fac : v=((i:ℝ)/L)*(1+t) := by dsimp [t]; field_simp; ring
  have sr : 0<s.re := by
    have h := (abs_le.1 ((Complex.abs_re_le_norm (s-z0)).trans hs)).1
    rw [Complex.sub_re,z0_spec.1] at h; linarith
  have sn : ‖s+1‖ ≤ 16 := by
    have h := norm_add_le (s-z0) (z0+1)
    rw [show s-z0+(z0+1)=s+1 by ring] at h
    have H := Complex.norm_le_abs_re_add_abs_im (z0+1)
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,z0_spec.1,z0_spec.2] at H
    norm_num at H; linarith
  have hw : ‖weight s v-weight s ((i:ℝ)/L)‖ ≤ 32*t := by
    rw [fac,weight_mul _ (by positivity : 0 ≤ (i:ℝ)/L) (by linarith : 0≤1+t),← mul_sub_one,norm_mul]
    have h1 := weight_norm sr (v := (i:ℝ)/L) ((one_le_div Lp).mpr (by dsimp [i]; push_cast; linarith))
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using (small_weight s sn t t0 tmax).1)
  have hr := weights_error hs L k hL hk
  have hR : ‖weight s ((i:ℝ)/L) - scaled (approx L k)‖ ≤ k*(1/60000:ℝ) := by simpa [i,norm_sub_rev] using hr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (weight s ((i:ℝ)/L)) _).trans (by
    have K : (k:ℝ) ≤ 8192 := by exact_mod_cast hk
    linarith)

private lemma Q_linear {i : ℕ} {L v : ℝ} (hl : (i:ℝ) ≤ L*v) (hr : L*v < (i:ℝ)+1) :
    Q (L*v) = B i - 6*L*v/11 := by
  have H : ⌊L*v⌋₊=i := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) i] : 0 ≤ L*v)).mpr ⟨hl,hr⟩
  rw [Q,H]; ring

private noncomputable def grid (L k : ℕ) : ℝ := ((L:ℝ)+k)/L

private lemma grid_step {L : ℕ} (hL : 0 < L) (k : ℕ) : grid L k < grid L (k+1) := by
  dsimp [grid]; push_cast; apply (div_lt_div_iff_of_pos_right (by exact_mod_cast hL : (0:ℝ)<L)).2; linarith

private lemma weight_cont (s : ℂ) {a b : ℝ} (ha : 0<a) (_hab : a≤b) :
    ContinuousOn (weight s) (Icc a b) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply Complex.continuousAt_ofReal_cpow_const
  exact Or.inr (by linarith [hx.1])

private lemma cell {s : ℂ} (hs : ‖s-z0‖ ≤ 1/100000) {L : ℕ} (hL : 4096 ≤ L) (k : ℕ) (hk : k ≤ 8192) :
    let i := L+k
    let p := scaled (approx L k)
    let lo := grid L k
    let hi := grid L (k+1)
    ‖(∫ v in lo..hi, (Q (L*v):ℂ)*weight s v) - (err i:ℂ)*p / (11*L)‖ ≤
      (3/20)*((|err i|:ℝ)+3)/(11*L) := by
  let i := L+k
  let p := scaled (approx L k)
  let lo := grid L k
  let hi := grid L (k+1)
  let g (v : ℝ) := (B i:ℝ)-6*L*v/11
  change ‖(∫ v in lo..hi, (Q (L*v):ℂ)*weight s v) - (err i:ℂ)*p / (11*L)‖ ≤ _
  have Lp : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have hlh : lo<hi := grid_step (by omega) _
  have lr : lo=(i:ℝ)/L := by dsimp [lo,grid,i]; push_cast; ring
  have hr : hi=((i:ℝ)+1)/L := by dsimp [hi,grid,i]; push_cast; ring
  have hd : hi-lo=1/(L:ℝ) := by rw [lr,hr]; ring
  have G : ∀ v ∈ Ioo lo hi, Q (L*v)=g v := by
    intro v hv; apply Q_linear
    · rw [lr] at hv; linarith [(div_lt_iff₀ Lp).mp hv.1]
    · rw [hr] at hv; linarith [(lt_div_iff₀ Lp).mp hv.2]
  rw [intervalIntegral.integral_congr_Ioo_of_le hlh.le (g := fun v ↦ (g v:ℂ)*weight s v)
    (fun v hv ↦ by rw [G v hv])]
  have hW : ContinuousOn (weight s) (Icc lo hi) := weight_cont s (by rw [lr]; exact div_pos (by dsimp [i]; positivity) Lp) hlh.le
  have gcont : Continuous (fun v ↦ (g v:ℂ)) := by dsimp [g]; fun_prop
  have hplus : IntervalIntegrable (fun v ↦ (g v:ℂ)*weight s v) volume lo hi :=
    ((gcont.continuousOn.mul hW).intervalIntegrable_of_Icc hlh.le)
  have hminus : IntervalIntegrable (fun v ↦ (g v:ℂ)*p) volume lo hi :=
    (gcont.mul continuous_const).intervalIntegrable _ _
  have ig : (∫ v in lo..hi, g v) = (err i:ℝ)/(11*L) := by
    have iden : g = fun x ↦ (B i:ℝ)-(6*(L:ℝ)/11)*x := by funext x; dsimp [g]; ring
    rw [iden]
    have hc : IntervalIntegrable (fun v : ℝ ↦ (6*(L:ℝ)/11)*v) volume lo hi :=
      ((by fun_prop) : Continuous (fun v : ℝ ↦ (6*(L:ℝ)/11)*v)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (B i:ℝ)) (g := fun v : ℝ ↦ (6*(L:ℝ)/11)*v) intervalIntegrable_const hc,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,lr,hr]
    simp only [smul_eq_mul,err]; push_cast; field_simp; ring
  have ig' : (∫ v in lo..hi, (g v:ℂ)*p) = (err i:ℂ)*p / (11*L) := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,ig]
    push_cast; ring
  rw [← ig',← intervalIntegral.integral_sub hplus hminus]
  have hem : ∀ v ∈ Ι lo hi, ‖(g v:ℂ)*weight s v-(g v:ℂ)*p‖ ≤ ((|err i|:ℝ)+3)/11*(3/20) := by
    intro v hv
    rw [uIoc_of_le hlh.le] at hv
    have hw := weight_cell hs hL hk v hv.1.le (by simpa [hi,grid,Nat.cast_add,Nat.cast_one,add_assoc] using hv.2)
    have hh : ‖(g v:ℂ)‖ ≤ ((|err i|:ℝ)+3)/11 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      have E : (err i:ℝ) = 11*(B i:ℝ)-6*(i:ℝ)-3 := by unfold err; push_cast; ring
      have I₁ : (i:ℝ) ≤ v*L := (div_le_iff₀ Lp).mp (lr ▸ hv.1.le)
      have I₂ : v*L ≤ (i:ℝ)+1 := (le_div_iff₀ Lp).mp (hr ▸ hv.2)
      dsimp [g]; constructor <;> linarith [le_abs_self (err i:ℝ),neg_abs_le (err i:ℝ)]
    rw [← mul_sub,norm_mul]; exact mul_le_mul hh hw (norm_nonneg _) (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hem
  rw [abs_of_pos (sub_pos.mpr hlh),hd] at h
  convert h using 1; ring

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private def inputA : ℕ := 0x890446094080540841052445844482560494094151450954054905051440491548954050554825460980640981440484594041444904254046040405450855090444948581454650850516094194550954554861494045040554850951440954804455054054424151044805154961450444950941254961484091050595460541041445540841051440594461455540450451450954054405040055050581440494660841084050054961594155944594860595094051440840454660890545094095550854194425460981580981454904490051450954194961494144198805154041445045054850890491084009550854454904444085155541840055050594054805450580950454960544080545054041540841051444950895a54418954405454640450416054425440841450594040445044041560949194940950581565608890051440840454805050540954094560584040446450841444041045540554041454460954041560480560595084145440841444950840005090444494058490444814052050595460851450840054051044154950941450494048445044051450841144905440482444948490445054041450455054505640482414540854181154144154158554860454191860950494405051444948495040546044005550994454056440955804091054550550441454460994806455640458805050505440891840950440051450841650445194540950442540441044109450881860958480444944582560494054051460954164869868494550995804546084406444004560455054905404051054950840040041140050581540850594081540481054051054194550850454905404442440950454925440881445045198850958082540488080445054051450441041445944441454640594049460594154844490544460491450841040051460994194605494094950841554444450545440881458949594164825144054954454491450482450854454925450855806444948851440841454081054488050052044805040051044180050455084154050541564604850051440841450841052044814451048040045541490480454405444405444045154188184805484091440481040045041041044081004446050554154805144154824051450840244805040440440481040051460440040544084081560940450595084545050152054950894806091444548595194850450004041141440441444194460481444049044049440590480041405441490859090440490451450494050445054154550890454905444085155640840151440482454851804440554046444805040505450840450595008540594051450850450416440840454844494904050441450441040055050594560585194058594446454860490445440881450495050540594141540441045141450954154861480505054081540950440051450482560445194050490451450954494046095144154560854145140441540555084151440955058805051444080445440841052445950880454185184009460441051540494041560541450555050540594041154850890585450594164849480545044051450555054506540540540581454904490051450954090444594041450581444049460955850454094051440441454969864594091444504594154406054050054095460551460455164804154405444045450595054464924441404055094081154140550494490440594405454080480505460482440481051540594041440941454405050044054045440554190481560494094045094194660490594504054181460954454825460594044151054054814051490950594560484191860841254960451446540494154825460840454461854856460895804540994826460442450495054144154182565605994954904994814055850954540841454040040481041241054851880444090445450958540491450954154850850645460495064860858091084081550841150540950541450494560451440840154905144905454099948498154806560542540541459904590492450954194560595640554045040506440482440480050404050441450855194404454091440481444406404052050485184194054145064948490445044041440841040050450981440581540451440954040445044040550880444904154406050405440481454950484191054951840040041440450595041440850051050484184049460481040445054054414451490958090445154004560481454046091045540854194405050051054045450850594081550554084045084009460595054846051045550494154806054051054095080540594141568844450445450880450495850541044091450550494144554141450854450444194446444045040051440482454805050540958080460580560841094051054005454848590582560494094045094194948494480545044091450481050051040540954159090444660841565505884192054194850841052444644582440594424051054195550850454904054045050441051441490494560481044051054051440594040041405441050454490440490515050594054815450954560545440541484049460594494825440955804495054154154045154150554964514954a50881054141450495154945554960455941954085080504440841454805040051469904594141454460950542564604490446440451450841052444154005540554050646064154948495080645050492450595051445844454950481044050044051450594090445044194904481050548854182560454094052440480464805041444194180540580454805540594804055044158494805454044080445054051440441050540950440444185184049460481444054484150480451450594040041405241054851850440490055054150440451054560454045050446054056548494194805054584054861850581094091450841052045844480450481540851460482041540494041404151050495050440490546050494090445044008041141460441154055994904850545440481150481051440450451450954094046084091050595044144050051054084184009090481041005054548594195859444490055050554154560894141444441450954594561484184190581550955095145054848594041540840565905440516460895150454950851440481444059094064824151054860850492054081550958480444824051054850850545044051450495090444950482444044490445044154560554054446055085094850858051084091450841050540950454850546040445054008540841454405044181460840052445850894814491054950850541564604490446440481450481044544150480450580540441054042041041054844450040041404054549594054560405044051084045450590494805058181440841050540890440404451054951950441450941254844444091450595054905045145054181560540454055550850554846095144150454460542540441554604850446460442540441454450850051054805450484850494424455094190454905454640890446440891450959904454050045440594094815440481464950880545450855158894928841040405460481041444444480040545084080404451054195008540490091050554460451440851490854080545450851440950450445054154450941041444814451450950494446091484950859194054944495804451440841484049450594094905095085194854914851465909840051058950950442454844594446495640840094484045150480444904444085050052044805091444194049450494194051450854054491440442444045450590480251460541450554041540490051054948494905455940955640840645460881450590491540490582450441444505440482444805050051050540594150481444814051050408560841094051044005560554095145154460954805050451050491840594150482540444081505460441444005005540494082405484494144554154460845042505460499094850958081404051054890890541094195508494158a05454604444041494908490451054660851484840251044045154049440841414540954050594446052044825412
private def inputB : ℕ := 0x4b2b388e2936baa9f2e39db3e3b3368b7af8cfa7b38e39a2af89ab278b223b2f32aeb9bbcb3739ef3efadb8b23eb3da3e8af38e99d2a37bdb2af397bda8d33fb3926be29368fadbf8b2db3e3a320f339a2ef2928c3bdf9febeb3f38da28bbcb3b38ff2e7a7b39e39bb2b0db3e7bdb9a7a3789acb3acb2d283f2ebb2a8b7f9a0f33e3a3b38f2ef3a23b389e2936af2ffa6fa3bb8b273a7a29b3e22b289f3b7b8f39ff2b0da28ba3338f8ef3a22bb29a892f8f89bacf89f28f3f29ba29abca0332ab8eb2a98d33fb2db2838d29ef39b2e2ab28db296b3a29abab2b389b2f3b3e299b8b9979a79efacb9db3cba336aeaf23b283f3eb8fa3f88d3bcf29bacfa3bf8ba3333a2da3ca0db29f2b7b8f29e29293b29b3ea2aeb9f2e38db3e7afbaef3f8bb2a3a82f2f3b388d3bca08258339e2cf89e2938d39ef2cbb38a9a3cbb7a29acb7acf89e2a22b38db2926bea9bb8f8bb3e7aab3ab2db2920db3e7b3b8ef29faab3ba29bbbf9e9da3bebadb29b2ebb7b2f8eaeada29b893aa30d2a320d29832f29e339fb2b0da29b2934a9ad2882f9b28ba3aa3a8b79a6a3a8da2920b2492890ab33e7a369e98db286a3228a2920db2823a289f38b3f2bb31d3bcba336aebf7acb02259a29a9eb29a8b28ba3ca098e9b2f328b2db2e32b39ef2cbb3a8b7f8a1da29bad8a8f8baa3233b28b3f0b8f8db2cb27a28baabb2329b2920f33ef3b78efabbacb2ba29b2f338f99e292d9b3e7ada33389e3ca0db29f2b78cb2db3eb8b3da7bcb9b629e3f29da3f3a336a22ba2936bf28b9b683b29378b89f39b3f338f897acb3bb3e7aba3b28db3f3b3e38e39bb2b0db3e32af89b39a8bb3fb2e38da29bbfbbe36acbe7a338c38fb3db2f7a27a3a8bb3f3aeda988f389798f2eb28fa3b88a33b29a29378f89a39ba330a38ba3e729f2e38b39ef2cfb2399b3eba7b3e29d38e98db3cfbca9db297bcb6be2e7a7b28badbafb2f8b8fa7b29b2f39a799ff3fbecbe98fb3ee29b882292593ada2a32bb3ee2db3e7acb3bb2f3acb8d289f29738f39b2ef2da287b36b3b8feae7a3f39e39bf2f2db3e7bcff8f8b233a29a28322329b2f7a2b8da29aa388d32b69e39b3bab2b289a2920cb39a39e2da3e22b288f28ab27a3323a29bbca9d3bda08268b3f268b0d32a68bb2922b38e9adb3e32b782f29b8b34be2e7a330d38bb2cf89f3e28b283b3f3ab34bf2e7a338d38f238f99faab2bb28b2fb3928db3cb9af99b2eb2a7aba8b20da29ba3338f88b38f2938d383baaf39f2e38b39eeaea3b28db2930d238f9f32af29ff3a9d39eb2936aeb9a3e98d39ff2cbb238b329369b2ef2928d38da3e2098e932eb28b3733e3a7b3ef3ba39a8bb3eba7a3f8af39e78b79cfbedbef29399b2f7bbfbcbf9f8b232a29ba320dbf2f99bacf39fb2b2ba2db2936a783e3e33b39eeaf23b32db3f36baaef2928c28db3e32b29eca933ab99f2e38da28ba326a798e38ba3e3e88f29eba3b8a22b38da29338f28a9b68bb29a8ea9ca2db3e2098d93adb28b0f39ca2d3bcb8b32b38feae7a33ba3adb3938db2934baa8b29e2db29278b8989d32f328b3b32e32b282259b2978ffb2b3ba29729368b2db3e38b28d33f29a30d38a6833292433baf9fbeab0f33e7bcb99aa9b3efbda9a739f3f3db3aaf89e28ff3a37b2f72ef2da29a8f38e99d3acb2d389f3ea2a98d3acb3b28db2f32af29a8ab2b29ef3e3ab3cb3acb8d28db29338f2eb3b22b382e29ba3299b2836bb2e9ad3bcb39fb2b2ba29b292ba728b38e293892493aab082623bbf8ef2328d28bb3cba3399a29338b288ad3bdf29b397aaa8db3f3b32db399f38b8ff2cfab3da72eb39e29fb2b2bb29e29bacb0d3a3b2ab2e9af39cbb3bb8b2ba2db3fcae30ba3e3a7a29bbca3bb2f7aeda9223b2926aaa823b2888ad39f0b8b0d33eb2da2db2e23bb2da3cb2b39eb3926a9adb3cbab36af2f78eeaf8ada29a8bb3e3b33cb7aedadbf3a0d3bcf29baafabbf8a0ea8b728ab2a8b30d2a336a78bb2e78db2e3ada29a8bb3ca1db39b3e278b0d3babb3bf8ff8a3bb29b3cb78b39b29ab3a29aa330d338f9ca6a98d322f2938d283f3e3db7acfa332d32da3e729e2a273b29a830f8b898eab9af9eb2b273b2f3acf8988d3acb3939fcae7b3bb2a89bb2b2d3bcb6aa1d28b78ba299b8f8cfab34a9e4
private def inputC : ℕ := 0x20420408240824040020901008080422108228208210104940410901024084844220824900824420420421108020421124410924020810924404124240828021101028084200810208a24020084208420404124020240400800824220808920820408210910228084224244820220421140824088908920824908924409044424020220400824910220824844201024910020208920424020908104084840408400821124425044220408210920824082124425044408040840420428924240424080402108224901008080421108020a24209044224924020220408844220824900824200820400080920420428084200810909140808080808020801024425044a24084928908228910240428920824020844201008020224245020420424220824040924920808902224204124240828084a01028084224420408420040844220824902224425044424084202228400821124020084208810220424408820420410840808004024920808908224420408208040221124924088200080920420428900824400824220428040920408910940424201000824220424020084901008080421108210920810929124202210924200824224244020220402140424204124201008084220428900800808220408020084940824421224424040920428084944940810420040844201008020224400820420424040924040908940428200800808244220808084208020080408924020924020084224209020924020084940410020940428920808084224201008084208424820200008020820408208424020a08420408210084020880420428924240808844220808002024020840408084910920824084220410900810208220408020844220808081108420424200810104208424408420408220424020084220408920424220425100810104084224040224088081124084202124084a08924409010224088848240824810424200820421108210910210920400824240408002024920828908224020944201024928020040840424224810920408084224209020a24400844224944020228400820420420424201010848201024810200080844220808085120408221224224040920408104900808080408080824220810088240824a08400808210908228104940410900824020844240824902144409228248210908920828928020224240808200844208002008940408920424420424020020840424424820200080002002044002020428084901008810a24040084900810080424020840424088908920808810224420424020208104201024810224422124201010084208810221228408820928040104900810401000808220424020844220408080402108228908208084224244020a24020424240428902124408208420424208240410844220808080400080844240828902224240424424040910920808084924208208220424224201010084228424424a24085110104844200824424908224210844220410104220808908224422124220808928021108210910408844201008084224040080424210400820040880408400820400080840408088002020408920808084900820424084944240410220040844201008084220808080422010210084208840410020002008924084420410020224200824208200824208020221124088402208400824408040844200810080400080220402010080408040080040208240420424902124400821108084910104020844220808010108400820400808020200810080400080844240408002000824201008040084940824020220428920808224220420104880424424820424400840821108208910228921224408810220004000802044084200808084208088908240410084208020420408020424200828810400080084020908084420808a20820408020420408844220410900820408220424084908920810810224420424208040221124944040200204844200810104224408848020208020924020244208400820400820424220808020220428920080224020a24020844220808810220402144201008020224408208424420400820408084220408080400080920420428908940428221224020a08a24208244224409010420408224201010084220410920420424020a24084084900808080408844084220824902124409044400820420424040084901024810200080844220410104940408221224020810420408844220824908424020240824844202124225020224084221100808084900824920808084844201024920428400820421108201000808224201008080422108228920810020224088221208004024240408080421124020424020084940424084220424920420424020a24020081124408820420428224220428902144408424400824220408020844220424920424220444900824020900828084224420408420040844220824901020408208a24020084220428084208020424240824928220408901024020844200808084224425228244228901021108208810228902124200840424020801024040924240424844240408921144400802124200824208020224220428920424209110884208084020020920824040081124084020920410908420408020a24200824224040020400820424240410104200810080421124020a24020084201024084224200820420040200824020224200824902220410084940410901024020220824088909140410810a24220400824088084240824908224404124240428900808084840424020910084020844420824810a24225010408088848240808082124425010221108244900810902124404124240808020224209048224408944240810928020224040a24404144240408104220410920424084202124088104944940428a24424910810428910084020928220824908901008084224020002000810080402084080424408848400808201020408224220824a08900810844220824902124408820220444224240410920444409020228040840808040084920808081120424040920424084220410908940408844201008008124420421108420424224040a28910210a02124400844940424104900824084228a20408a20410884220824902224225010a24944020924020220400820444200810104200810002020400800820408084220808921224200808224040844200810084208200844020020880420410221208088900824084220444424408420408220408020084201008080400080810220828084200828084900808844201024900800808220408020020920810020208420402124200840420400824200810084224424810408088840424424848200080002002108020220428920402108040220040840420410202208020424240410080400808220424020908084208844420824a01020408221124002008940410084224020240821010224901008902224200820420040840424020224220808810a24040084920424901008020220808004024240428920424408240421010224920410902124400840424020840424040920800824020a24084084948408208220408224220810020220410928220424080408040844220424810424084208924084084220808908220408202224208244208020220400080844200810104224400820420424040928040020240428020940808080824020840424002024224408408a20428104940410901024020220824088910910210908400824220408040844220410080420040840400824040924084a20820408209140808084944920428408088880424088910220808080422108209108228104200828908104020840424088924920808810224420400824020220420408080421108084420410908940410080408020840424020844200828900800080084020908080420408908420408020420421120420428900824402124220824908940424224200824084408020424240428908424404124201024928020210920424084902124020221124084810924425108844424911120810080424084084220410921124424224924425010224a24088924040220800820408201008084224400820400080844248a20408a24084084224209020920424104944240408420408244200808844220808080422108202124002024900824900820444240444084910910210920800844220420410884220428920421108228208208910920410080408020801008020844220428901020408220408088910810210080420424410224088104940408901024020884200810020244400820402108202224088020900828020224400824900828910020020920408084a08424400824224020201000808220424020844200808080420424040920408020208088221208020424240410084208020908408084810400808844220428900800080084020884080424408848220408020420040920424084810200808840424225010224020220420408240424020944910210902224400820424228200824409048220428080824040844220808080422010228208210020220410084901008844240410100402124020424020084020084840420410920420408020420424240420410901020408220408004000802044084240408081124020928a24420410220424224200810081120410080421108020220408844220824901024020240808040840420428920408084200820040840424040202208004020820410080402001020424224408a24088928228908208420040920420424902124225020424084084208208084220824908a24225044408088202220428084920824920824844220424408408a24020084901008020944a20424200821144240810921120408910920808844200810084208020a20824021110104084840424409020220410880424040084920824a08400808210104020840424408820220424220408020844220410920820408210920410104208020208420408220408084908940424900824208240424820220824408820228020840808040844220808080420424040920408910220424240400808220424004008901008084224200820408088084240808002022108228220810910084210840424424820220424084944240408420408244200810084220410080408224202120410020220428020900808080424020100402010080424408208220040002002100800824224424a24020908940400820408020840808020224220428810424400820428088084201008080420424040420408020020208840424424848920408084220824082124408208208040844220428920424420420408844220424088084940424020224020924920808810924408240824844202120408908240424104900808084924240410220408244240408104900808084224208820220040840424400824220410210220410908104208920824088810224420424224244040420408244201010844220824a28810208900820040224200828901024402124200810084244424820400824224220808921128410910888408080400800824240410080402108208208210002000824220808040020020208840424088920080224020420080840420424908240408844201008844420808901000824224220808844201024810220408220424084908220824080402108210084208844220824810424208240821110210920808a21224020910908210928020208844201008084408020424220428901024420420824820221224408910844408844244a20828200080840428424820920408104224408208a24208244424944040200100908408020221120410020208420408208040220420040880408400820821108202224020424220410902224020844220808900824210844200808104208020224220428810400404844240424084220424900802124020420040840424424408424420424224a24040924944040200844224240810084220428810421124020420428104220408084208220424200810104208400820420040840420424020a24084810402108210084020840420401008940808080824020840408002024940424901024844221124209020924400820420408840420410848200828902120410104900808201002120424240408084208002020040924020424040104020910208424084208924084908240808220404120424240410a20824408820928040084020020840424410820420424080824088924820210902128440424224240408208020084424420808420408840424245020221110210200404840408020221124020424201008084084224040924020810a2420824042201021010490208
private def packedB : ℕ := 0xa09090a080808090809090705060705040302030304030304050505040403040506060505060705050605060707070708070809090a08090a0a0a090a090a0a0a0a08080909090a0b0b0b0c0c0d0e0c0d0c0c0d0e0f0f0e0e0f1010111010110f10110f0f100f10100e0d0d0d0e0f10100e0d0e0e0e0d0e0d0c0d0e0e0c0c0d0c0a070809090a0908090a0b0a0b090909090a0b0a0a0b0c0b0c0b0c0d0d0e0f0f0e0e0f0e0f0e0f100f10110f101112121313141314151616161718191a19191a1a1b1b1b1c1a1a1b1a1718191a1b1b1a1b1a1b1c1d1c1d1d1b1c1d1d1e1e1c1c1c1c1d1e1d1e1f1c1d1e1e1d1e1c1d1e1e1d1d1c1a1b1b1c1d1d1d1e1f20202020212020201f2021222122222121222324232425262627262624252524242324252627272828292829292827262727262728292a28272625262627262425262728272728282929292a2b2c2d2e2b2b2c2b2b2c2b2c2c2d2c2d2d2e2f2d2e2f2e2c2d2c2829292a292a292a2a292a2a28282829292a2b2c2a2a2928282626232425252626272728292a2a2b2a2b2c2d2d2e2f303030303132333333333233343536363536373536353636343432313233333435353434353435353536353637343536373839393a39393a3b393a3b3c3c3b3b3c3d3d3e3d3d3e3d3e3f403d3e3f3e3f3f3f40404140403f403d3e3e3f3e3f3e3f4041414041424343434445454646464746474746464748484647464748494746464646474646464546474747474646474646464645454142424344454444444545454647464746464646434344444546464748494a49494945464748464746474849494748494947474848494849494748494a4948494a4a4b4c4c4b4c4d4d4b48494a4a4b4a4a4b4948494a4a484847464746474747474848494848494a4a4b4c4d4e4f4e4d4e4e4f505051514f50515051525253545151525150515150515252515152535351514f5050515051515253514f4f4e4f4e4e4c4b4b4c4d4e4d4e4e4e4f4f5051515152535152525352535453535455565758585958585859555656575755545252535454515251525152525051525354515253535455555455565654515151525353535252515252514f4e4d4d4e4e4f504e4f5050514f4e4f4f4f50505051505051525351505051525352524f50515251525253545554545253535455555252515252525152535453534c4d4c4d4c4c4b4b4b4c4d4b4b4c4c4c4d4c4b4b4b4a4b49494948494849494a4b4c4d4d4d4c4c4d4d4e4d4e4d4d494a4a484949484846474849494a4a4b4a4b4c4b4b4b4c4b4b4c4c4a4a4a4a4a4a4949474848484849484847464747474847474848464645454545454647464646474646454645464745434444454444444546454647464746474849494747464746464647484646464746474646464748474848464748494849494a4a4b4c4d4d4d4d4e4d4d4d4e4d4e4f4f4f4f504f50515150505152524f504f505051505050515252515152535453505152525352514d4e4f505151505152535453535455535454555656545555565758595754555554555655565758575858595858575857585959595a58595a5b5c5c595a5b5b5c5d5d5e5f605e5e5e5f5f5d5e5d5d5c5d5c5d5e5d5b5b5c5c5d5c5a5b5c5d5c5b5758585959595858575859595a5959595a595a5b5c5c5d5d5b5c5d5e5d5c5b5c5d5e5c5b5a5959585757585859585856575758575858595a5a5a5857575758595958595a595a5b5b5c5b5b5c5d5a5b5c5a5b5b5b5b5c5b5c5d5d5e5d5e5f605f5f606162636263646464656565666768676768696a6b6c69696a6b6b6c6a6a6a68696a696965656667676666676869676869696a69696a6866676765666767686969686864605f5e5f5b5c5b5c5c5b5c5d5e5c5b5c5b5c5d5e5e5c5b5c5d5e5b5b5a595a5b58595958595a58595a5b5b5c5c5d5c5c5d5c5b5c5d5d5e5d5d5e5c5c5c5b5b5b595a5b5c5a5a5b5c5c5d5c5d5e5f5f5d5c5b5c5c5c5d5b5b5c5c5d5e5e5e5e5f5e5f5f60615f5e5f5f605e5e5e5c5959595a595a5a5859595a5a5a595958575656565657585959595959585958595a5a5b5c595a5b5c5d5b5a5b5c5c5d5c5c5d5e5f5e5f5f60606060605f605f6061616060616060616061616261615f5e5a5b5b5c5b5c5b5c5d5e5e5d5e5f6060605f6061616262606162626363646363626363646566666665656566656666666768686665646565666766676868696a6a6b6c6d6c6d6d6e6e6d6e6f6e6f6f6d6e6f6e6f7071727271727373737473747475747472737374737373747474757675767677787978797878797a7a7b797a7b7b7a7a7b7c7c7c7b7c7c7d7d7b7a797a7a7b7c797877787979787876777475747373737172706c6d6d6c6c6a6b6768676767686968686767686967686767686768696a6a6b6b6c6b6b6a6b6869696a6967676667676766666564656463636362636262636362625f5b5b5c5d5e5e5d5e5e5f5e5d5b5b5c5d5d5a5b5c5c5c5c595a5b5b5b595859595a5b5c5a5b5b5a5b5b5a58595a5a5a5758585959575655545050514f4e4d4c4b4b484744444444444344434445454645464748474546464747454647484847474546464747474646434444434142413f3f3c3c3a3a39383334343535363434302e2f302f2d2d2b2a2b2b2c2d2c2d2e2b2b2c2b2c2d2d2e2f2e2e2e2e2f2f302f302d2e2f2f2e2f2f2f303132313031323230312f3030313131303132323233333435363637373838383938373833313030302f30302e2e2c2d2d2d2c2d2d2e2e2e2f2e2d2c2d2d2d2b2a2b2a2a2828282929272829292828242324212223232223222322222324242324232321202120202121212122212122222021202020201f202120212122222324252323242323242424252425262525232324242425262728292927272425262526262424232323242525252525262424242122232425232223242424242122211f201f1f20202120201d1d1e1d1e1f1f20211e1e1f1f1d1e1f20211e1f1f2020211f1f201f1f201e1d1e1f20201d1d1b1b1c1d1c1c1c1c1c1d1d1d1e1d1b1c1a1a191a1a1b1919181713141415141514151516171718191918191a1a1b1a1b1c1d1b1c1c1c1d1e1f201f1f1f202121212222222322212221212122222220201f201f201f1f20212120212021221f202122232222212223242221201f1f2020201f2020212020212223222323242424252525252324232422232422212222232122232422221e1f1f201f201f1f1e1f1f202120202020202122232121202021202020202121222121222324242424252323242323242525262624252627272828292828292a2829292a2a2b28282728292a2728292a2b2c2a2a292a2b2b2b2b292a2b2c2c2d2c2d2e2e2b2c2b2c2c2d2c2c2a282828282929272726242525262626262728292a2928262627282727272828292924252626272625242324242525262424252623222324252624252625262626252627282929282928292a2728292a2b29272728292a2a292a29292a29292a2a2b2c2c2c2b2c2d2e2f2d2e2f3030302f3031312f3030303130302e2e2e2f2f302f2f3031323332323333343334343536343536333435333435333434353636363535353633333334343534343536373536343434343536363735343535353435363536353533333435343534353637373839393a3938393a38393a3738383939373635363637383738393a3b3c3c3c3d3e3e3f3f40413f40404040404041403f404142434242434444424341424341423f3f403e3f4041414142414243434344444544434445464647474848464546464747454647464644444546454645464748484948494a4a494a4b4b4c4c4c4c4c4b4c4a4748494a494a4a4847474849494849474849494848494a4a494a4949474848494a4a484949494a4b4947464445444546454645454445444242414041404142434142424344424142413f404140414041424240413f403d3d3b3c3c3a3a3b3c3c393a3b3c3d3c3c3d3c3c3b3c3c3d3e3d3d3e3e3c3d3e3c3c3c3b3c3d3c3d3d3e3e3f40413f3f403f4041414242434240404140414041404140414243434343444545434445464647454647484947464546474746464745464747454644454546454645464748464748494a4a4a4b4c4b4b4b494a4b4b4c4c4c4b4b4a4a4b4b4c4c4d4e4f4d4d4e4e4f4f4e4f505152504f5051505152525251525354535453535151515252525353535354555555555657585859575758595a5b5858595a5859595a5b5b5a5b5b5c5c5d5c5c5a5b5b5c5b5b5b5c5d5c5d5e5c5d5d5c5d5e5e5d5e5d5e5f5f6061626364626364656667676768696a6b6a6b6a6a6b6c6c6d6d6c6d6b6b6c6d6e6e6f6d6e6f707171717270706f706f70716f6b696867666565666463646565656565666664646361626161616162626362636364656566676464656566666665666768696768696a6a6a6a69696a696a6a6a6b6c6c6d6b6b6c6d6e6d6d6e6e6e6f6e6d6e6f6d6e6e6c6c6a696a6b6b6c6b6b6a6a6a6b6a6b6c6a6a6b6c6b6c6d6b6c6c6d6c6c6c6d6d6e6f706e6e6f6f70706d6d6a6b6c6d6c6d6c6d6d6e6d6d6e6d6e6f6e6f706e6f70707172737373727374737475757573747576767776777877777879777879777878797a7b7b7c7b7b7c7d7d7c7c7d7d7e7d7e7d7e7f80807f8081828282838483848585868788898a8788898a8b89888988868786868787858584848482827e7f7d7b797a797977787879787878797a7a7b7c7c7c7a7a7a7b7b797a7a7b7b7878777878787775767775737373727372727172727373727273747273747273737473747474757676767576757575767474727172726f6f6e6d696a68686968696a6869696768696768696a686868686969676868696a6866666566656563616162636262605f5f5f605f5e5e5f60605e5f5d5e5d5b5c5d5c5a5a595a5a5a5b5b5c5d5e5c5c5c5b5c5d5c5b5c5d5d5e5e5f5f60605c575657575555555455565758585756575755545552535352525151515051504e4e4f5050504f4f4e4d4b4a4a4b4a4b4c494a4b4b4a4b4a4a4b4b4c4c4c4b4c4d4e4f4c4d4c4c4c4d4c4d4e4f4b4b4b4c4d4c4c4b4b4b4c4d4b4b4b4a4b4b4a4a4a4b4c4d4b4b4b4c4b4c4d4e4d4b4c4b4c49494948494a48474849494a49484948494a4b4b4948494a4b4b4a4b4c4d4e4b4b49494a4948444546464745464748494a48494a4a4a4a4a494a4a4949494a4b4c4d4c4b4c4d4c4d4e4e4e4c4d4c4d4d4b4c4c4b4c4c4a4b4c4d4c494a4b494a4b4b4c4b4c4b4c4c4d4e4f4f4f4e4e4e4f4e4e4d4e4f4f504f4e4c4c4d4c4c4c4d4e4f4f504e4f504f4e4e4b4c4c4d4d4e4c4d4e4f4e4e4e4f4e4f4f4f4f505152515250515152515151525252535251515051525352525253545453515152514d4d4d4e4e4c4c4a4b4b4c4d4d4a4b4a4b4a4b4b494a4b4c4d4a4848494849494748494a49484746474846464645464743434444454646454545464748464748474849494a49494a4b48494a48484947484948494a4a4a4b4c4c4c4b4c4d4d4d4b4b4c4c4d4c4c494a4a4b4b4c4a4a4948494646464543444542434445464545464748474846464646474848474746474848494a4b4c4d4b4c4d4d4d4c4c4d4d4c4d4e4c4d4e4f4f4f4f4e4e4d4c4d4c4d4d4d4d4e4e4e4e4f504f4f4f4d4e4f5050504f504e4f4e4d4e4f4e4f4f50515253545453535453535354545554525253515152515150504f4e4f4e4f4f4e4f4f4f4e4e4f50505051525151504e4e4c4d4d4c4c4d4b4c4c4d4c4a4b4c4d4e4b47464745464646454445444344454545464444424243424242434443444243444546444445454445464646474647484849494a4b4c4a4b4c4c4d4e4d4b4c4d4c4d4c4c4a4a4b4c4b4c4b4c4d4e4e4e4e4f50504e4f5051514f4f5051525354515151525354525354535455555455565755545555565758565758575859595a5a5b5c5d5d5d5e5e5f5f5f606162626363646363626161626162616261626161626363636465666666676768696a6a6b6c6c6d6e6e6d6d6e6f707071727172737374757373747270717070706d6d6c6d6d6e6e6e6c6d6c68686869696a6b6b6c6d6c6c6d6d6e6f6e6f6e6e6e6f707070706f70717271717271727374747575767575747574747475757573737474747475747473717272737373717273747071717273717273737472737273737374737475737475767677777777777879797876777878787778777778777878797879797a7b7c7b7c7b7c7c7c7d7e7d7d7d7d7e7f7e7f808180807e7d7d7b7c79787677777878787778797a7b787978787879777776777879787978787877757675767777767677787778767778797a7978797a78797a7778787979777674747576767374737273737271727374737371727371727270707172726f70717273717172737474726f70717271716f70717272727273737172737273747272706d6d6d6e6d6e6e6c6d6d6e6e6b6b6a696a69696a68696a6b6969676767666666676768686565666767686666656666666364656565656364656464626162626363646263646566645f5e5f5d5e5e5e5d5c5d5e5e5d5e5e5f5f605e5e5c5c5d5a5a5b5c5b5c5d5b5c5d5c5c5a595a5a595a5b5a5b5c5d5c5c5c5d5b5b5c5b5b5a5a5a5b5a5a5b595a5b5c5c5d5e5e5e5e5e5f5e5f6061605e5f5e5f605f6061615f606060606161626162616263626061626061616161626161605e5f5f5e5e5f5f5f5f5f5f5d5c5d5c5c5b5c5c5d5b5b5c5c5c5c5d5c5c5b5958595a5b5958595a58575855545556565555545455565755565555535353525354545553545353545552535252525351514d4b4a4a4a494a4a4b4a494848494a4b48494a4b4c4d4d4e4f4f504f4e4e4f4e4f504f5051514f4f4d4d4e4f4e4e4c4b4c4c4d4d4a4a4b4a4a4b4a4b4b4c4b4c4c4d4e4c4d4e4b4b4c4b4b49494948494849494a4b4c4b4b494a4a4849464646454647454443444440413f403f3f3e3d3b383938393a393a3b3b3b3c3c3d3e3d3e3f3f404141424343444444444444414243444343424344454644454647474848494848494a4849484949494848474848494748494a4b4b4b4c4d4e4e4f4f50505151514f50504f50514f505150515252535253545555565556575857585859585959595959595a5a5b5c5a595a5a5b5959575858595a5b5c5d5b5c5d5d5b5c5b5c5d5e5e5f5d5d5e5f6060606160606162616263646363636364646262606161615f60606160616260606161606160606161606162616162616162606061616061615f5e5f60616160616263646363616161615f605e5f5f5e5e5f5f5f605f5e5f5e5f6060605f5f5d5e5e5e5e5f5e5e5f5f605f605f5f5e5e5f6061605f5e5f5f5f5d5c5c5c5d5c5c5b5c5b5b5a5b5b5c5c5d5e5f5d5e5f60615f5f60606060615f6061626161616061626262626161626361616160605e5f5e5f5f605f5f5d5c5d5c5d5e5b5c5d5e5d5d5d5e5e5e5f5e5e5f5f605f5d5c5c5d5c5d5e59595a5b5959575858595a5a57585757565755565657565651525253535353545455545454555554555554555554555655565758575757565758575858595a5b5b5c5a5a5a5b5a5a595a5b5b59595758585958585655555556575655565756565353545354555253545252514f50514f4e4d4b4a4948494a49494949494a46424142403e3e3f3f40414141424344454643444545464747464445444441424241413f3e3f404041404041424141424242404140414140414041413e3e3d3c3d3c3c3d3b3b3c3b3a38363636373635363737383839393a3b3c3c3b3b3a3b3b3b3a3b3c3b3b3b3c3d3d3d3d3c3c3c3a3b3b3b3b3c3b3c3d3d3e3f3e3f403f403f403f3f3f3f404041404041404140414142434243444141424341424243444546474545464546474748484848494748494a4a4b4a494a4b4a4a4a4b4b4b4c4b4b4c4b4c4d4e4b4b4a4b4c4d4d4e4e4f4e4e4d4e4d4d4d4e4e4e4f4e4e4d4d4e4f4d4d4c4c4c4d4e4e4e4e4d4d4e4b4c4b4a4b4c4c4a4a4b4b4c4b4b4a4a4a4b4a4a4a4b4b4a4b4b4a4b4c4d4c4d4d4c4d4e4d4d4d4e4e4f4e4f4f4f505151525250505150504f5051514f4f4f4f5050515050515253545555545454555653545151525352505152535451525353525353545452525151515253535454555454525353535455555654545556575757585959595a5a5a5b5b5c5c5b5a59575556565657565655535253535353525252524e4c4c4d4d4e4d4d4a484646464746454647464747484946464747454546434443424342434444454545464544454546464443444445454644444546444242434344454545444445454645434445464544454444444543444544454646464647464747464544454544444344444444444545464545464746464747474747484747474848484848494a49494a4a4b4b4c4d4e4b4c4d4d4e4f4e4e4e4f5051514f4f4f505050504e4e4d4e4d4d4b4b4c4d4c4d4c4d4e4f4f4d4e4f4f504e4f4e4f50514f4f50505152525252535454545455555556555656575859595a595a5b5b5657575657585758595a595a5a5b5a5a595a595a5b5b5b5b5a5b5c5d5e5e5d5d5e5f5f60606162636462615d5e5f5f5f5e5c5c5d5d5e5e5d5d5b5b5b5a5b5a5a5a5a57575857585555555454545252515252535352515253545251525353545352535453545555535454555555545455565454555555565656565454535453535151525352535253545553535051525252525352535452535354535454555654535454555353545151515051525252535353535454545554555655565758595a5a58595a5b5c5c5d5e5f5d5d5a5b5c5c5d5e5d5e5d5d5c5d5c5d5c5d5e5f5d5d5e5e5f60605e5e5f5e5f5f5e5f5f605f5e5d5e5e5e5e5e5d5e5f5f5d5c5b5c5c5c5c595a595a5758575657565758555657585958585958585758575757565755555554555452515253545353515051525051504f4f4b4c4d4d4e4f4e4f5050514f50515251525253535454555555565555565758585656555655555655545554545554555553545555565556575655545556575554545251525351525353545352515252524e4e4b4c4d4e4f4c4c4d4e4c4b4b494a4b4b4b4a4a4b4c4b4c4b4b4c4d4e4f4d4e4f505050504f4f4f504f4d4e4f4e4f504f504f4f5051515051525252525152535455525152504e4f4e4d4e4f4f4f4f4e4e4f4e4f4f4e4d4e4f4e4e4f5051525351515152535252535454555454555556575757565656565452535354555555545454555453545453545554555657565656565757575756535455555453515152525353545252535453515150515050505152505151525351525151525354545453545354545352525152535452
private abbrev lastRow := 6742


private def rowB (i : ℕ) := 11*i/6 + (packedB >>> (8*i)) % 256 - 80
private def rowA : ℕ → ℕ
  | 0 => 1
  | n+1 => let v := 2*rowB n; v + if inputC.testBit v then 1 else 0

private def prefixBits (mask j : ℕ) := mask % (1 <<< (j+1))
private def candidate (i : ℕ) : Round :=
  let x := rowA i
  let y := rowB i
  ⟨x,y,x+y,prefixBits inputA x,prefixBits inputB y,prefixBits inputC (x+y)⟩

private def isFreeAt (mask lo r : ℕ) : Bool :=
  decide (lo ≤ r) && !mask.testBit r && (List.range (r-lo)).all (fun k ↦ mask.testBit (lo+k))

private def legal (s t : Round) : Bool :=
  isFreeAt (occupied s) (2*s.b) t.a &&
  isFreeAt (put (occupied s) t.a) (s.b+1) t.b &&
  (t.c==t.a+t.b) && (t.as==put s.as t.a) && (t.bs==put s.bs t.b) && (t.cs==put s.cs t.c)

private def checkRows (j : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => legal (candidate (j+k)) (candidate (j+k+1)) && checkRows j k

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private lemma free_cert {m lo r : ℕ} (h : isFreeAt m lo r = true) : firstFree m lo = r := by
  simp [isFreeAt] at h
  obtain ⟨⟨hl,hr⟩,hs⟩ := h
  apply le_antisymm (firstFree_le hl hr)
  by_contra! hh
  have ff := firstFree_spec m lo
  have U := hs (firstFree m lo-lo) (by omega)
  rw [show lo + (firstFree m lo-lo) = firstFree m lo by omega,ff.2.1] at U
  contradiction

private lemma legal_step {s t : Round} (h : legal s t=true) : advance s=t := by
  simp only [legal,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hA,hB⟩,hc⟩,ha⟩,hb⟩,hC⟩ := h
  obtain ⟨a,b,c,as,bs,cs⟩ := t
  simp only at *
  dsimp [advance]
  rw [free_cert hA,free_cert hB,← hc,← ha,← hb,← hC]

private lemma range_rows (j k : ℕ) (h : checkRows j k=true) (i : ℕ) (hi : j ≤ i) (hi' : i<j+k) :
    advance (candidate i)=candidate (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkRows,Bool.and_eq_true] at h
    by_cases H : i=j+k
    · subst i; exact legal_step h.1
    · exact ih h.2 (by omega)

private theorem rows0 : checkRows 0 96=true := by decide +kernel
private theorem rows96 : checkRows 96 96=true := by decide +kernel
private theorem rows192 : checkRows 192 96=true := by decide +kernel
private theorem rows288 : checkRows 288 96=true := by decide +kernel
private theorem rows384 : checkRows 384 96=true := by decide +kernel
private theorem rows480 : checkRows 480 96=true := by decide +kernel
private theorem rows576 : checkRows 576 96=true := by decide +kernel
private theorem rows672 : checkRows 672 96=true := by decide +kernel
private theorem rows768 : checkRows 768 96=true := by decide +kernel
private theorem rows864 : checkRows 864 96=true := by decide +kernel
private theorem rows960 : checkRows 960 96=true := by decide +kernel
private theorem rows1056 : checkRows 1056 96=true := by decide +kernel
private theorem rows1152 : checkRows 1152 96=true := by decide +kernel
private theorem rows1248 : checkRows 1248 96=true := by decide +kernel
private theorem rows1344 : checkRows 1344 96=true := by decide +kernel
private theorem rows1440 : checkRows 1440 96=true := by decide +kernel
private theorem rows1536 : checkRows 1536 96=true := by decide +kernel
private theorem rows1632 : checkRows 1632 96=true := by decide +kernel
private theorem rows1728 : checkRows 1728 96=true := by decide +kernel
private theorem rows1824 : checkRows 1824 96=true := by decide +kernel
private theorem rows1920 : checkRows 1920 96=true := by decide +kernel
private theorem rows2016 : checkRows 2016 96=true := by decide +kernel
private theorem rows2112 : checkRows 2112 96=true := by decide +kernel
private theorem rows2208 : checkRows 2208 96=true := by decide +kernel
private theorem rows2304 : checkRows 2304 96=true := by decide +kernel
private theorem rows2400 : checkRows 2400 96=true := by decide +kernel
private theorem rows2496 : checkRows 2496 96=true := by decide +kernel
private theorem rows2592 : checkRows 2592 96=true := by decide +kernel
private theorem rows2688 : checkRows 2688 96=true := by decide +kernel
private theorem rows2784 : checkRows 2784 96=true := by decide +kernel
private theorem rows2880 : checkRows 2880 96=true := by decide +kernel
private theorem rows2976 : checkRows 2976 96=true := by decide +kernel
private theorem rows3072 : checkRows 3072 96=true := by decide +kernel
private theorem rows3168 : checkRows 3168 96=true := by decide +kernel
private theorem rows3264 : checkRows 3264 96=true := by decide +kernel
private theorem rows3360 : checkRows 3360 96=true := by decide +kernel
private theorem rows3456 : checkRows 3456 96=true := by decide +kernel
private theorem rows3552 : checkRows 3552 96=true := by decide +kernel
private theorem rows3648 : checkRows 3648 96=true := by decide +kernel
private theorem rows3744 : checkRows 3744 96=true := by decide +kernel
private theorem rows3840 : checkRows 3840 96=true := by decide +kernel
private theorem rows3936 : checkRows 3936 96=true := by decide +kernel
private theorem rows4032 : checkRows 4032 96=true := by decide +kernel
private theorem rows4128 : checkRows 4128 96=true := by decide +kernel
private theorem rows4224 : checkRows 4224 96=true := by decide +kernel
private theorem rows4320 : checkRows 4320 96=true := by decide +kernel
private theorem rows4416 : checkRows 4416 96=true := by decide +kernel
private theorem rows4512 : checkRows 4512 96=true := by decide +kernel
private theorem rows4608 : checkRows 4608 96=true := by decide +kernel
private theorem rows4704 : checkRows 4704 96=true := by decide +kernel
private theorem rows4800 : checkRows 4800 96=true := by decide +kernel
private theorem rows4896 : checkRows 4896 96=true := by decide +kernel
private theorem rows4992 : checkRows 4992 96=true := by decide +kernel
private theorem rows5088 : checkRows 5088 96=true := by decide +kernel
private theorem rows5184 : checkRows 5184 96=true := by decide +kernel
private theorem rows5280 : checkRows 5280 96=true := by decide +kernel
private theorem rows5376 : checkRows 5376 96=true := by decide +kernel
private theorem rows5472 : checkRows 5472 96=true := by decide +kernel
private theorem rows5568 : checkRows 5568 96=true := by decide +kernel
private theorem rows5664 : checkRows 5664 96=true := by decide +kernel
private theorem rows5760 : checkRows 5760 96=true := by decide +kernel
private theorem rows5856 : checkRows 5856 96=true := by decide +kernel
private theorem rows5952 : checkRows 5952 96=true := by decide +kernel
private theorem rows6048 : checkRows 6048 96=true := by decide +kernel
private theorem rows6144 : checkRows 6144 96=true := by decide +kernel
private theorem rows6240 : checkRows 6240 96=true := by decide +kernel
private theorem rows6336 : checkRows 6336 96=true := by decide +kernel
private theorem rows6432 : checkRows 6432 96=true := by decide +kernel
private theorem rows6528 : checkRows 6528 96=true := by decide +kernel
private theorem rows6624 : checkRows 6624 96=true := by decide +kernel
private theorem rows6720 : checkRows 6720 22=true := by decide +kernel
private theorem each_step (i : ℕ) (h : i < lastRow) : advance (candidate i)=candidate (i+1) := by
  change i<6742 at h
  by_cases h3360 : i<3360
  · by_cases h1632 : i<1632
    · by_cases h768 : i<768
      · by_cases h384 : i<384
        · by_cases h192 : i<192
          · by_cases h96 : i<96
            · exact range_rows 0 96 rows0 i (by omega) (by omega)
            · exact range_rows 96 96 rows96 i (by omega) (by omega)
          · by_cases h288 : i<288
            · exact range_rows 192 96 rows192 i (by omega) (by omega)
            · exact range_rows 288 96 rows288 i (by omega) (by omega)
        · by_cases h576 : i<576
          · by_cases h480 : i<480
            · exact range_rows 384 96 rows384 i (by omega) (by omega)
            · exact range_rows 480 96 rows480 i (by omega) (by omega)
          · by_cases h672 : i<672
            · exact range_rows 576 96 rows576 i (by omega) (by omega)
            · exact range_rows 672 96 rows672 i (by omega) (by omega)
      · by_cases h1152 : i<1152
        · by_cases h960 : i<960
          · by_cases h864 : i<864
            · exact range_rows 768 96 rows768 i (by omega) (by omega)
            · exact range_rows 864 96 rows864 i (by omega) (by omega)
          · by_cases h1056 : i<1056
            · exact range_rows 960 96 rows960 i (by omega) (by omega)
            · exact range_rows 1056 96 rows1056 i (by omega) (by omega)
        · by_cases h1344 : i<1344
          · by_cases h1248 : i<1248
            · exact range_rows 1152 96 rows1152 i (by omega) (by omega)
            · exact range_rows 1248 96 rows1248 i (by omega) (by omega)
          · by_cases h1440 : i<1440
            · exact range_rows 1344 96 rows1344 i (by omega) (by omega)
            · by_cases h1536 : i<1536
              · exact range_rows 1440 96 rows1440 i (by omega) (by omega)
              · exact range_rows 1536 96 rows1536 i (by omega) (by omega)
    · by_cases h2496 : i<2496
      · by_cases h2016 : i<2016
        · by_cases h1824 : i<1824
          · by_cases h1728 : i<1728
            · exact range_rows 1632 96 rows1632 i (by omega) (by omega)
            · exact range_rows 1728 96 rows1728 i (by omega) (by omega)
          · by_cases h1920 : i<1920
            · exact range_rows 1824 96 rows1824 i (by omega) (by omega)
            · exact range_rows 1920 96 rows1920 i (by omega) (by omega)
        · by_cases h2208 : i<2208
          · by_cases h2112 : i<2112
            · exact range_rows 2016 96 rows2016 i (by omega) (by omega)
            · exact range_rows 2112 96 rows2112 i (by omega) (by omega)
          · by_cases h2304 : i<2304
            · exact range_rows 2208 96 rows2208 i (by omega) (by omega)
            · by_cases h2400 : i<2400
              · exact range_rows 2304 96 rows2304 i (by omega) (by omega)
              · exact range_rows 2400 96 rows2400 i (by omega) (by omega)
      · by_cases h2880 : i<2880
        · by_cases h2688 : i<2688
          · by_cases h2592 : i<2592
            · exact range_rows 2496 96 rows2496 i (by omega) (by omega)
            · exact range_rows 2592 96 rows2592 i (by omega) (by omega)
          · by_cases h2784 : i<2784
            · exact range_rows 2688 96 rows2688 i (by omega) (by omega)
            · exact range_rows 2784 96 rows2784 i (by omega) (by omega)
        · by_cases h3072 : i<3072
          · by_cases h2976 : i<2976
            · exact range_rows 2880 96 rows2880 i (by omega) (by omega)
            · exact range_rows 2976 96 rows2976 i (by omega) (by omega)
          · by_cases h3168 : i<3168
            · exact range_rows 3072 96 rows3072 i (by omega) (by omega)
            · by_cases h3264 : i<3264
              · exact range_rows 3168 96 rows3168 i (by omega) (by omega)
              · exact range_rows 3264 96 rows3264 i (by omega) (by omega)
  · by_cases h5088 : i<5088
    · by_cases h4224 : i<4224
      · by_cases h3744 : i<3744
        · by_cases h3552 : i<3552
          · by_cases h3456 : i<3456
            · exact range_rows 3360 96 rows3360 i (by omega) (by omega)
            · exact range_rows 3456 96 rows3456 i (by omega) (by omega)
          · by_cases h3648 : i<3648
            · exact range_rows 3552 96 rows3552 i (by omega) (by omega)
            · exact range_rows 3648 96 rows3648 i (by omega) (by omega)
        · by_cases h3936 : i<3936
          · by_cases h3840 : i<3840
            · exact range_rows 3744 96 rows3744 i (by omega) (by omega)
            · exact range_rows 3840 96 rows3840 i (by omega) (by omega)
          · by_cases h4032 : i<4032
            · exact range_rows 3936 96 rows3936 i (by omega) (by omega)
            · by_cases h4128 : i<4128
              · exact range_rows 4032 96 rows4032 i (by omega) (by omega)
              · exact range_rows 4128 96 rows4128 i (by omega) (by omega)
      · by_cases h4608 : i<4608
        · by_cases h4416 : i<4416
          · by_cases h4320 : i<4320
            · exact range_rows 4224 96 rows4224 i (by omega) (by omega)
            · exact range_rows 4320 96 rows4320 i (by omega) (by omega)
          · by_cases h4512 : i<4512
            · exact range_rows 4416 96 rows4416 i (by omega) (by omega)
            · exact range_rows 4512 96 rows4512 i (by omega) (by omega)
        · by_cases h4800 : i<4800
          · by_cases h4704 : i<4704
            · exact range_rows 4608 96 rows4608 i (by omega) (by omega)
            · exact range_rows 4704 96 rows4704 i (by omega) (by omega)
          · by_cases h4896 : i<4896
            · exact range_rows 4800 96 rows4800 i (by omega) (by omega)
            · by_cases h4992 : i<4992
              · exact range_rows 4896 96 rows4896 i (by omega) (by omega)
              · exact range_rows 4992 96 rows4992 i (by omega) (by omega)
    · by_cases h5952 : i<5952
      · by_cases h5472 : i<5472
        · by_cases h5280 : i<5280
          · by_cases h5184 : i<5184
            · exact range_rows 5088 96 rows5088 i (by omega) (by omega)
            · exact range_rows 5184 96 rows5184 i (by omega) (by omega)
          · by_cases h5376 : i<5376
            · exact range_rows 5280 96 rows5280 i (by omega) (by omega)
            · exact range_rows 5376 96 rows5376 i (by omega) (by omega)
        · by_cases h5664 : i<5664
          · by_cases h5568 : i<5568
            · exact range_rows 5472 96 rows5472 i (by omega) (by omega)
            · exact range_rows 5568 96 rows5568 i (by omega) (by omega)
          · by_cases h5760 : i<5760
            · exact range_rows 5664 96 rows5664 i (by omega) (by omega)
            · by_cases h5856 : i<5856
              · exact range_rows 5760 96 rows5760 i (by omega) (by omega)
              · exact range_rows 5856 96 rows5856 i (by omega) (by omega)
      · by_cases h6336 : i<6336
        · by_cases h6144 : i<6144
          · by_cases h6048 : i<6048
            · exact range_rows 5952 96 rows5952 i (by omega) (by omega)
            · exact range_rows 6048 96 rows6048 i (by omega) (by omega)
          · by_cases h6240 : i<6240
            · exact range_rows 6144 96 rows6144 i (by omega) (by omega)
            · exact range_rows 6240 96 rows6240 i (by omega) (by omega)
        · by_cases h6528 : i<6528
          · by_cases h6432 : i<6432
            · exact range_rows 6336 96 rows6336 i (by omega) (by omega)
            · exact range_rows 6432 96 rows6432 i (by omega) (by omega)
          · by_cases h6624 : i<6624
            · exact range_rows 6528 96 rows6528 i (by omega) (by omega)
            · by_cases h6720 : i<6720
              · exact range_rows 6624 96 rows6624 i (by omega) (by omega)
              · exact range_rows 6720 22 rows6720 i (by omega) (by omega)

private theorem checked_candidate (n : ℕ) (hn : n ≤ lastRow) : prefixRound n=candidate n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change advance (prefixRound n) = _
    rw [ih (by omega)]
    exact each_step n (by omega)

private lemma all_bits (j : ℕ) (hj : j ≤ 12288) :
    inputB.testBit j = true ↔ ∃ i, b i=j := by
  have last : b lastRow=12290 := by rw [b,checked_candidate _ le_rfl]; decide +kernel
  have full : (candidate lastRow).bs=inputB := by decide +kernel
  rw [← full,← checked_candidate _ le_rfl,seenB]
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_,hi⟩
    by_contra! h; have := monoB h; omega

private lemma B_next (i : ℕ) (hi : i+1 ≤ 12288) :
    B (i+1) = B i + (if inputB.testBit (i+1) then 1 else 0) := by
  classical
  rw [B,count_succ]
  by_cases h : inputB.testBit (i+1)=true
  · simp [h,(all_bits _ hi).1 h]
  · simp [h,mt (all_bits _ hi).2 h]

end Complementary


namespace Complementary
open OMA.S_oeis_a299636 Finset

private structure Sample where
  p : Zpair
  count : ℕ
  w : ℤ
  mass : ℤ
deriving DecidableEq

private def seed (y : ℕ) : Sample := ⟨(S,0),y,0,0⟩

private def advanceSample (i : ℕ) (q : Sample) : Sample :=
  let e : ℤ := 11*q.count-6*i-3
  ⟨numericalStep i q.p,q.count + if inputB.testBit (i+1) then 1 else 0,
    q.w + e*q.p.1,q.mass+|e|+3⟩

private def roll (i : ℕ) (q : Sample) : ℕ → Sample
  | 0 => q
  | n+1 => advanceSample (i+n) (roll i q n)

private lemma roll_add (i m n : ℕ) (q : Sample) :
    roll i q (m+n)=roll (i+m) (roll i q m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advanceSample (i+(m+n)) (roll i q (m+n))=advanceSample ((i+m)+n) (roll (i+m) (roll i q m) n)
    rw [ih,add_assoc]

private lemma block_run {L k n : ℕ} {seed₀ u v : Sample} (h : roll L seed₀ k=u) (g : roll (L+k) u n=v) :
    roll L seed₀ (k+n)=v := by rw [roll_add,h,g]

private lemma rolled_stats (L K N : ℕ) (hK : L+K ≤ 12288) (hN : B L=N) :
    let q := roll L (seed N) K
    q.p = approx L K ∧ q.count=B (L+K) ∧
    q.w = ∑ k ∈ range K, err (L+k)*(approx L k).1 ∧
    q.mass = ∑ k ∈ range K, (|err (L+k)|+3) := by
  induction K with
  | zero => simp [roll,seed,approx,hN]
  | succ k ih =>
    obtain ⟨hp,hc,hw,hm⟩ := ih (by omega)
    simp only [roll,advanceSample,approx,Finset.sum_range_succ]
    rw [hp,hc,hw,hm,show L+(k+1)=L+k+1 by omega,B_next _ (by omega)]
    simp only [err,true_and]; omega

end Complementary


namespace Complementary
open OMA.S_oeis_a299636 Finset

private theorem initial_6144 : Complementary.B 6144=3331 := by
  have ha : b 3330 ≤ 6144 := by rw [b,checked_candidate _ (by decide)]; decide +kernel
  have hb : 6144 < b 3331 := by rw [b,checked_candidate _ (by decide)]; decide +kernel
  have hi := (lt_count monoB 6144 3330).2 ha
  have hj : ¬ 3331 < Complementary.B 6144 := fun h ↦ (not_le_of_gt hb) ((lt_count monoB _ _).1 h)
  change 3330<Complementary.B 6144 at hi
  omega
private theorem run_6144_64 : roll 6144 (seed 3331) 64 = ⟨(4174993612,(-609080442)),3356,(-78599310844622),18733⟩ := by
  decide +kernel
private theorem run_6144_128 : roll 6144 (seed 3331) 128 = ⟨(3974470730,(-1178441442)),3400,(-153559398219730),37259⟩ := by
  exact block_run (k := 64) (n := 64) run_6144_64 (by decide +kernel)
private theorem run_6144_192 : roll 6144 (seed 3331) 192 = ⟨(3702671330,(-1698877997)),3441,(-205266406322842),50870⟩ := by
  exact block_run (k := 128) (n := 64) run_6144_128 (by decide +kernel)
private theorem run_6144_256 : roll 6144 (seed 3331) 256 = ⟨(3369590538,(-2162963601)),3477,(-243119626067403),61744⟩ := by
  exact block_run (k := 192) (n := 64) run_6144_192 (by decide +kernel)
private theorem run_6144_320 : roll 6144 (seed 3331) 320 = ⟨(2985660767,(-2565029613)),3511,(-275546444266727),72136⟩ := by
  exact block_run (k := 256) (n := 64) run_6144_256 (by decide +kernel)
private theorem run_6144_384 : roll 6144 (seed 3331) 384 = ⟨(2561490669,(-2901108633)),3550,(-300664505228805),81320⟩ := by
  exact block_run (k := 320) (n := 64) run_6144_320 (by decide +kernel)
private theorem run_6144_448 : roll 6144 (seed 3331) 448 = ⟨(2107630759,(-3168848025)),3583,(-317389565078118),88691⟩ := by
  exact block_run (k := 384) (n := 64) run_6144_384 (by decide +kernel)
private theorem run_6144_512 : roll 6144 (seed 3331) 512 = ⟨(1634367429,(-3367399506)),3617,(-337821402642414),99760⟩ := by
  exact block_run (k := 448) (n := 64) run_6144_448 (by decide +kernel)
private theorem run_6144_576 : roll 6144 (seed 3331) 576 = ⟨(1151546014,(-3497290350)),3661,(-346098023970246),105694⟩ := by
  exact block_run (k := 512) (n := 64) run_6144_512 (by decide +kernel)
private theorem run_6144_640 : roll 6144 (seed 3331) 640 = ⟨(668422898,(-3560281383)),3700,(-348686302680557),108561⟩ := by
  exact block_run (k := 576) (n := 64) run_6144_576 (by decide +kernel)
private theorem run_6144_704 : roll 6144 (seed 3331) 704 = ⟨(193545967,(-3559216470)),3739,(-348627407854561),109494⟩ := by
  exact block_run (k := 640) (n := 64) run_6144_640 (by decide +kernel)
private theorem run_6144_768 : roll 6144 (seed 3331) 768 = ⟨((-265337764),(-3497867659)),3776,(-348851694697571),113013⟩ := by
  exact block_run (k := 704) (n := 64) run_6144_704 (by decide +kernel)
private theorem run_6144_832 : roll 6144 (seed 3331) 832 = ⟨((-701348982),(-3380779711)),3815,(-351306494244947),118092⟩ := by
  exact block_run (k := 768) (n := 64) run_6144_768 (by decide +kernel)
private theorem run_6144_896 : roll 6144 (seed 3331) 896 = ⟨((-1108519244),(-3213117130)),3851,(-357878726946193),125468⟩ := by
  exact block_run (k := 832) (n := 64) run_6144_832 (by decide +kernel)
private theorem run_6144_960 : roll 6144 (seed 3331) 960 = ⟨((-1481812689),(-3000516378)),3885,(-367849214797754),133414⟩ := by
  exact block_run (k := 896) (n := 64) run_6144_896 (by decide +kernel)
private theorem run_6144_1024 : roll 6144 (seed 3331) 1024 = ⟨((-1817128414),(-2748945476)),3917,(-377173609418038),139290⟩ := by
  exact block_run (k := 960) (n := 64) run_6144_960 (by decide +kernel)
private theorem run_6144_1088 : roll 6144 (seed 3331) 1088 = ⟨((-2111286013),(-2464572669)),3950,(-383849604528728),142887⟩ := by
  exact block_run (k := 1024) (n := 64) run_6144_1024 (by decide +kernel)
private theorem run_6144_1152 : roll 6144 (seed 3331) 1152 = ⟨((-2361996499),(-2153645513)),3987,(-390961704624108),146251⟩ := by
  exact block_run (k := 1088) (n := 64) run_6144_1088 (by decide +kernel)
private theorem run_6144_1216 : roll 6144 (seed 3331) 1216 = ⟨((-2567820934),(-1822381289)),4025,(-403161789769816),151373⟩ := by
  exact block_run (k := 1152) (n := 64) run_6144_1152 (by decide +kernel)
private theorem run_6144_1280 : roll 6144 (seed 3331) 1280 = ⟨((-2728118997),(-1476869365)),4061,(-420024273583204),157923⟩ := by
  exact block_run (k := 1216) (n := 64) run_6144_1216 (by decide +kernel)
private theorem run_6144_1344 : roll 6144 (seed 3331) 1344 = ⟨((-2842989633),(-1122985742)),4101,(-447298310463288),167892⟩ := by
  exact block_run (k := 1280) (n := 64) run_6144_1280 (by decide +kernel)
private theorem run_6144_1408 : roll 6144 (seed 3331) 1408 = ⟨((-2913205641),(-766319866)),4136,(-478948994890809),179069⟩ := by
  exact block_run (k := 1344) (n := 64) run_6144_1344 (by decide +kernel)
private theorem run_6144_1472 : roll 6144 (seed 3331) 1472 = ⟨((-2940144106),(-412113465)),4173,(-512196210556084),190607⟩ := by
  exact block_run (k := 1408) (n := 64) run_6144_1408 (by decide +kernel)
private theorem run_6144_1536 : roll 6144 (seed 3331) 1536 = ⟨((-2925714317),(-65211055)),4211,(-552318106762595),204464⟩ := by
  exact block_run (k := 1472) (n := 64) run_6144_1472 (by decide +kernel)
private theorem run_6144_1600 : roll 6144 (seed 3331) 1600 = ⟨((-2872284572),269978424),4249,(-599180031844421),220805⟩ := by
  exact block_run (k := 1536) (n := 64) run_6144_1536 (by decide +kernel)
private theorem run_6144_1664 : roll 6144 (seed 3331) 1664 = ⟨((-2782609279),589509523),4281,(-646120503036316),237573⟩ := by
  exact block_run (k := 1600) (n := 64) run_6144_1600 (by decide +kernel)
private theorem run_6144_1728 : roll 6144 (seed 3331) 1728 = ⟨((-2659757358),889918461),4314,(-688078530394015),253151⟩ := by
  exact block_run (k := 1664) (n := 64) run_6144_1664 (by decide +kernel)
private theorem run_6144_1792 : roll 6144 (seed 3331) 1792 = ⟨((-2507043058),1168232419),4352,(-727635748316531),268639⟩ := by
  exact block_run (k := 1728) (n := 64) run_6144_1728 (by decide +kernel)
private theorem run_6144_1856 : roll 6144 (seed 3331) 1856 = ⟨((-2327959845),1421970755),4390,(-770831429145923),286688⟩ := by
  exact block_run (k := 1792) (n := 64) run_6144_1792 (by decide +kernel)
private theorem run_6144_1920 : roll 6144 (seed 3331) 1920 = ⟨((-2126118097),1649139071),4424,(-812373609569471),305494⟩ := by
  exact block_run (k := 1856) (n := 64) run_6144_1856 (by decide +kernel)
private theorem run_6144_1984 : roll 6144 (seed 3331) 1984 = ⟨((-1905187086),1848216970),4460,(-849057257648959),323869⟩ := by
  exact block_run (k := 1920) (n := 64) run_6144_1920 (by decide +kernel)
private theorem run_6144_2048 : roll 6144 (seed 3331) 2048 = ⟨((-1668841648),2018140395),4495,(-882359785523407),342660⟩ := by
  exact block_run (k := 1984) (n := 64) run_6144_1984 (by decide +kernel)
private theorem run_6144_2112 : roll 6144 (seed 3331) 2112 = ⟨((-1420713780),2158279375),4535,(-915408004953441),364276⟩ := by
  exact block_run (k := 2048) (n := 64) run_6144_2048 (by decide +kernel)
private theorem run_6144_2176 : roll 6144 (seed 3331) 2176 = ⟨((-1164349336),2268412003),4566,(-942011801032329),384977⟩ := by
  exact block_run (k := 2112) (n := 64) run_6144_2112 (by decide +kernel)
private theorem run_6144_2240 : roll 6144 (seed 3331) 2240 = ⟨((-903169856),2348695429),4600,(-962022255601805),404488⟩ := by
  exact block_run (k := 2176) (n := 64) run_6144_2176 (by decide +kernel)
private theorem run_6144_2304 : roll 6144 (seed 3331) 2304 = ⟨((-640439548),2399634536),4634,(-975899986554574),422556⟩ := by
  exact block_run (k := 2240) (n := 64) run_6144_2240 (by decide +kernel)
private theorem run_6144_2368 : roll 6144 (seed 3331) 2368 = ⟨((-379237314),2422049020),4668,(-984603489119777),439786⟩ := by
  exact block_run (k := 2304) (n := 64) run_6144_2304 (by decide +kernel)
private theorem run_6144_2432 : roll 6144 (seed 3331) 2432 = ⟨((-122433608),2417039447),4703,(-989256367891164),458422⟩ := by
  exact block_run (k := 2368) (n := 64) run_6144_2368 (by decide +kernel)
private theorem run_6144_2496 : roll 6144 (seed 3331) 2496 = ⟨(127327940,2385952874),4734,(-989309967126441),475395⟩ := by
  exact block_run (k := 2432) (n := 64) run_6144_2432 (by decide +kernel)
private theorem run_6144_2560 : roll 6144 (seed 3331) 2560 = ⟨(367644549,2330348476),4763,(-986037668723627),489066⟩ := by
  exact block_run (k := 2496) (n := 64) run_6144_2496 (by decide +kernel)
private theorem run_6144_2624 : roll 6144 (seed 3331) 2624 = ⟨(596364104,2251963681),4802,(-980376167079287),500876⟩ := by
  exact block_run (k := 2560) (n := 64) run_6144_2560 (by decide +kernel)
private theorem run_6144_2688 : roll 6144 (seed 3331) 2688 = ⟨(811591099,2152681117),4836,(-970602038437833),514928⟩ := by
  exact block_run (k := 2624) (n := 64) run_6144_2624 (by decide +kernel)
private theorem run_6144_2752 : roll 6144 (seed 3331) 2752 = ⟨(1011689074,2034496754),4860,(-961833227082093),524886⟩ := by
  exact block_run (k := 2688) (n := 64) run_6144_2688 (by decide +kernel)
private theorem run_6144_2816 : roll 6144 (seed 3331) 2816 = ⟨(1195279820,1899489512),4895,(-956949959010903),529507⟩ := by
  exact block_run (k := 2752) (n := 64) run_6144_2752 (by decide +kernel)
private theorem run_6144_2880 : roll 6144 (seed 3331) 2880 = ⟨(1361239670,1749792516),4919,(-955129189456371),532278⟩ := by
  exact block_run (k := 2816) (n := 64) run_6144_2816 (by decide +kernel)
private theorem run_6144_2944 : roll 6144 (seed 3331) 2944 = ⟨(1508693268,1587566190),4951,(-960000235751905),535855⟩ := by
  exact block_run (k := 2880) (n := 64) run_6144_2880 (by decide +kernel)
private theorem run_6144_3008 : roll 6144 (seed 3331) 3008 = ⟨(1637005096,1414973383),4982,(-968586716477852),541480⟩ := by
  exact block_run (k := 2944) (n := 64) run_6144_2944 (by decide +kernel)
private theorem run_6144_3072 : roll 6144 (seed 3331) 3072 = ⟨(1745769042,1234156503),5014,(-983399447492738),550418⟩ := by
  exact block_run (k := 3008) (n := 64) run_6144_3008 (by decide +kernel)
private theorem run_6144_3136 : roll 6144 (seed 3331) 3136 = ⟨(1834796419,1047216837),5043,(-1002147154155077),561052⟩ := by
  exact block_run (k := 3072) (n := 64) run_6144_3072 (by decide +kernel)
private theorem run_6144_3200 : roll 6144 (seed 3331) 3200 = ⟨(1904102617,856196019),5075,(-1031180322828364),576759⟩ := by
  exact block_run (k := 3136) (n := 64) run_6144_3136 (by decide +kernel)
private theorem run_6144_3264 : roll 6144 (seed 3331) 3264 = ⟨(1953892747,663059669),5114,(-1057678809202213),590686⟩ := by
  exact block_run (k := 3200) (n := 64) run_6144_3200 (by decide +kernel)
private theorem run_6144_3328 : roll 6144 (seed 3331) 3328 = ⟨(1984546424,469683141),5156,(-1076737362308682),600556⟩ := by
  exact block_run (k := 3264) (n := 64) run_6144_3264 (by decide +kernel)
private theorem run_6144_3392 : roll 6144 (seed 3331) 3392 = ⟨(1996602103,277839385),5196,(-1089289195093851),607051⟩ := by
  exact block_run (k := 3328) (n := 64) run_6144_3328 (by decide +kernel)
private theorem run_6144_3456 : roll 6144 (seed 3331) 3456 = ⟨(1990740973,89188837),5229,(-1099871318377512),612547⟩ := by
  exact block_run (k := 3392) (n := 64) run_6144_3392 (by decide +kernel)
private theorem run_6144_3520 : roll 6144 (seed 3331) 3520 = ⟨(1967770814,(-94728780)),5267,(-1106224763188023),615944⟩ := by
  exact block_run (k := 3456) (n := 64) run_6144_3456 (by decide +kernel)
private theorem run_6144_3584 : roll 6144 (seed 3331) 3584 = ⟨(1928609834,(-272500785)),5300,(-1114419654952541),620344⟩ := by
  exact block_run (k := 3520) (n := 64) run_6144_3520 (by decide +kernel)
private theorem run_6144_3648 : roll 6144 (seed 3331) 3648 = ⟨(1874270768,(-442846145)),5335,(-1122202459459266),624625⟩ := by
  exact block_run (k := 3584) (n := 64) run_6144_3584 (by decide +kernel)
private theorem run_6144_3712 : roll 6144 (seed 3331) 3712 = ⟨(1805845278,(-604618427)),5370,(-1129091885880788),628556⟩ := by
  exact block_run (k := 3648) (n := 64) run_6144_3648 (by decide +kernel)
private theorem run_6144_3776 : roll 6144 (seed 3331) 3776 = ⟨(1724488877,(-756807283)),5400,(-1139026147916411),634392⟩ := by
  exact block_run (k := 3712) (n := 64) run_6144_3712 (by decide +kernel)
private theorem run_6144_3840 : roll 6144 (seed 3331) 3840 = ⟨(1631406402,(-898538505)),5432,(-1153656232998608),643299⟩ := by
  exact block_run (k := 3776) (n := 64) run_6144_3776 (by decide +kernel)
private theorem run_6144_3904 : roll 6144 (seed 3331) 3904 = ⟨(1527838156,(-1029072830)),5476,(-1164303541396025),650184⟩ := by
  exact block_run (k := 3840) (n := 64) run_6144_3840 (by decide +kernel)
private theorem run_6144_3968 : roll 6144 (seed 3331) 3968 = ⟨(1415046837,(-1147803630)),5512,(-1168754146863681),653386⟩ := by
  exact block_run (k := 3904) (n := 64) run_6144_3904 (by decide +kernel)
private theorem run_6144_4032 : roll 6144 (seed 3331) 4032 = ⟨(1294305232,(-1254253553)),5548,(-1173520479296575),657096⟩ := by
  exact block_run (k := 3968) (n := 64) run_6144_3968 (by decide +kernel)
private theorem run_6144_4096 : roll 6144 (seed 3331) 4096 = ⟨(1166884736,(-1348070273)),5578,(-1178116695746717),661039⟩ := by
  exact block_run (k := 4032) (n := 64) run_6144_4032 (by decide +kernel)
private theorem run_6144_4160 : roll 6144 (seed 3331) 4160 = ⟨(1034044815,(-1429021489)),5619,(-1181867871999299),664599⟩ := by
  exact block_run (k := 4096) (n := 64) run_6144_4096 (by decide +kernel)
private theorem run_6144_4224 : roll 6144 (seed 3331) 4224 = ⟨(897023318,(-1496989227)),5655,(-1182690243682764),665917⟩ := by
  exact block_run (k := 4160) (n := 64) run_6144_4160 (by decide +kernel)
private theorem run_6144_4288 : roll 6144 (seed 3331) 4288 = ⟨(757027720,(-1551963613)),5693,(-1182490718614334),666583⟩ := by
  exact block_run (k := 4224) (n := 64) run_6144_4224 (by decide +kernel)
private theorem run_6144_4352 : roll 6144 (seed 3331) 4352 = ⟨(615227263,(-1594036176)),5732,(-1180305707364946),670012⟩ := by
  exact block_run (k := 4288) (n := 64) run_6144_4288 (by decide +kernel)
private theorem run_6144_4416 : roll 6144 (seed 3331) 4416 = ⟨(472745996,(-1623392819)),5766,(-1177920513859212),674594⟩ := by
  exact block_run (k := 4352) (n := 64) run_6144_4352 (by decide +kernel)
private theorem run_6144_4480 : roll 6144 (seed 3331) 4480 = ⟨(330656718,(-1640306490)),5799,(-1176351231390192),678635⟩ := by
  exact block_run (k := 4416) (n := 64) run_6144_4416 (by decide +kernel)
private theorem run_6144_4544 : roll 6144 (seed 3331) 4544 = ⟨(189975775,(-1645129710)),5832,(-1175640320219859),681552⟩ := by
  exact block_run (k := 4480) (n := 64) run_6144_4480 (by decide +kernel)
private theorem run_6144_4608 : roll 6144 (seed 3331) 4608 = ⟨(51658669,(-1638287005)),5868,(-1175354366101807),684115⟩ := by
  exact block_run (k := 4544) (n := 64) run_6144_4544 (by decide +kernel)
private theorem run_6144_4672 : roll 6144 (seed 3331) 4672 = ⟨((-83403506),(-1620267292)),5900,(-1175317475937047),685257⟩ := by
  exact block_run (k := 4608) (n := 64) run_6144_4608 (by decide +kernel)
private theorem run_6144_4736 : roll 6144 (seed 3331) 4736 = ⟨((-214386865),(-1591616284)),5937,(-1175394946585656),686024⟩ := by
  exact block_run (k := 4672) (n := 64) run_6144_4672 (by decide +kernel)
private theorem run_6144_4800 : roll 6144 (seed 3331) 4800 = ⟨((-340536817),(-1552929057)),5970,(-1175294776073453),686913⟩ := by
  exact block_run (k := 4736) (n := 64) run_6144_4736 (by decide +kernel)
private theorem run_6144_4864 : roll 6144 (seed 3331) 4864 = ⟨((-461169476),(-1504842705)),6004,(-1174773680772270),688382⟩ := by
  exact block_run (k := 4800) (n := 64) run_6144_4800 (by decide +kernel)
private theorem run_6144_4928 : roll 6144 (seed 3331) 4928 = ⟨((-575672429),(-1448029227)),6040,(-1175141617943122),689486⟩ := by
  exact block_run (k := 4864) (n := 64) run_6144_4864 (by decide +kernel)
private theorem run_6144_4992 : roll 6144 (seed 3331) 4992 = ⟨((-683504900),(-1383188636)),6076,(-1175223545009028),690078⟩ := by
  exact block_run (k := 4928) (n := 64) run_6144_4928 (by decide +kernel)
private theorem run_6144_5056 : roll 6144 (seed 3331) 5056 = ⟨((-784197372),(-1311042342)),6114,(-1177462183616976),693309⟩ := by
  exact block_run (k := 4992) (n := 64) run_6144_4992 (by decide +kernel)
private theorem run_6144_5120 : roll 6144 (seed 3331) 5120 = ⟨((-877350736),(-1232326843)),6150,(-1180089117942742),696648⟩ := by
  exact block_run (k := 5056) (n := 64) run_6144_5056 (by decide +kernel)
private theorem run_6144_5184 : roll 6144 (seed 3331) 5184 = ⟨((-962634952),(-1147787741)),6188,(-1184136433103496),701228⟩ := by
  exact block_run (k := 5120) (n := 64) run_6144_5120 (by decide +kernel)
private theorem run_6144_5248 : roll 6144 (seed 3331) 5248 = ⟨((-1039787340),(-1058174100)),6219,(-1188498010314002),705784⟩ := by
  exact block_run (k := 5184) (n := 64) run_6144_5184 (by decide +kernel)
private theorem run_6144_5312 : roll 6144 (seed 3331) 5312 = ⟨((-1108610472),(-964233151)),6259,(-1194755471026844),711779⟩ := by
  exact block_run (k := 5248) (n := 64) run_6144_5248 (by decide +kernel)
private theorem run_6144_5376 : roll 6144 (seed 3331) 5376 = ⟨((-1168969783),(-866705415)),6299,(-1204565943353025),720566⟩ := by
  exact block_run (k := 5312) (n := 64) run_6144_5312 (by decide +kernel)
private theorem run_6144_5440 : roll 6144 (seed 3331) 5440 = ⟨((-1220790872),(-766320140)),6337,(-1217953388192711),731958⟩ := by
  exact block_run (k := 5376) (n := 64) run_6144_5376 (by decide +kernel)
private theorem run_6144_5504 : roll 6144 (seed 3331) 5504 = ⟨((-1264056620),(-663791172)),6375,(-1237139999531840),747583⟩ := by
  exact block_run (k := 5440) (n := 64) run_6144_5440 (by decide +kernel)
private theorem run_6144_5568 : roll 6144 (seed 3331) 5568 = ⟨((-1298804039),(-559813175)),6409,(-1255788724925091),762326⟩ := by
  exact block_run (k := 5504) (n := 64) run_6144_5504 (by decide +kernel)
private theorem run_6144_5632 : roll 6144 (seed 3331) 5632 = ⟨((-1325121046),(-455058252)),6446,(-1276748459438254),778486⟩ := by
  exact block_run (k := 5568) (n := 64) run_6144_5568 (by decide +kernel)
private theorem run_6144_5696 : roll 6144 (seed 3331) 5696 = ⟨((-1343143039),(-350172932)),6485,(-1300088637584144),796162⟩ := by
  exact block_run (k := 5632) (n := 64) run_6144_5632 (by decide +kernel)
private theorem run_6144_5760 : roll 6144 (seed 3331) 5760 = ⟨((-1353049445),(-245775520)),6521,(-1327078993298163),816366⟩ := by
  exact block_run (k := 5696) (n := 64) run_6144_5696 (by decide +kernel)
private theorem run_6144_5824 : roll 6144 (seed 3331) 5824 = ⟨((-1355060162),(-142453801)),6562,(-1355751276214354),837723⟩ := by
  exact block_run (k := 5760) (n := 64) run_6144_5760 (by decide +kernel)
private theorem run_6144_5888 : roll 6144 (seed 3331) 5888 = ⟨((-1349432005),(-40763110)),6602,(-1390854859592743),863863⟩ := by
  exact block_run (k := 5824) (n := 64) run_6144_5824 (by decide +kernel)
private theorem run_6144_5952 : roll 6144 (seed 3331) 5952 = ⟨((-1336455118),58775294),6635,(-1426665824422221),890705⟩ := by
  exact block_run (k := 5888) (n := 64) run_6144_5888 (by decide +kernel)
private theorem run_6144_6016 : roll 6144 (seed 3331) 6016 = ⟨((-1316449431),155675503),6672,(-1460832940802192),916643⟩ := by
  exact block_run (k := 5952) (n := 64) run_6144_5952 (by decide +kernel)
private theorem run_6144_6080 : roll 6144 (seed 3331) 6080 = ⟨((-1289761145),249487969),6709,(-1497564918590480),945010⟩ := by
  exact block_run (k := 6016) (n := 64) run_6144_6016 (by decide +kernel)
private theorem run_6144_6144 : roll 6144 (seed 3331) 6144 = ⟨((-1256759277),339800198),6742,(-1534557950151267),974233⟩ := by
  exact block_run (k := 6080) (n := 64) run_6144_6080 (by decide +kernel)
private theorem sums_6144 :
    (∑ k ∈ range 6144, err (6144+k)*(approx 6144 k).1) = -1534557950151267 ∧
    (∑ k ∈ range 6144, (|err (6144+k)|+3)) = 974233 := by
  obtain ⟨_,_,h₁,h₂⟩ := rolled_stats 6144 6144 3331 (by decide) initial_6144
  rw [run_6144_6144] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩
private theorem initial_4096 : Complementary.B 4096=2214 := by
  have ha : b 2213 ≤ 4096 := by rw [b,checked_candidate _ (by decide)]; decide +kernel
  have hb : 4096 < b 2214 := by rw [b,checked_candidate _ (by decide)]; decide +kernel
  have hi := (lt_count monoB 4096 2213).2 ha
  have hj : ¬ 2214 < Complementary.B 4096 := fun h ↦ (not_le_of_gt hb) ((lt_count monoB _ _).1 h)
  change 2213<Complementary.B 4096 at hi
  omega
private theorem run_4096_64 : roll 4096 (seed 2214) 64 = ⟨(4084695013,(-899608189)),2248,(-69272543784565),16656⟩ := by
  decide +kernel
private theorem run_4096_128 : roll 4096 (seed 2214) 128 = ⟨(3703413534,(-1699559878)),2285,(-124399609197190),30927⟩ := by
  exact block_run (k := 64) (n := 64) run_4096_64 (by decide +kernel)
private theorem run_4096_192 : roll 4096 (seed 2214) 192 = ⟨(3184160274,(-2373219368)),2320,(-169049256703309),44045⟩ := by
  exact block_run (k := 128) (n := 64) run_4096_128 (by decide +kernel)
private theorem run_4096_256 : roll 4096 (seed 2214) 256 = ⟨(2562232166,(-2902813188)),2361,(-203829208186272),56219⟩ := by
  exact block_run (k := 192) (n := 64) run_4096_192 (by decide +kernel)
private theorem run_4096_320 : roll 4096 (seed 2214) 320 = ⟨(1873254211,(-3278955887)),2392,(-228463646517324),67592⟩ := by
  exact block_run (k := 256) (n := 64) run_4096_256 (by decide +kernel)
private theorem run_4096_384 : roll 4096 (seed 2214) 384 = ⟨(1151558937,(-3499867554)),2434,(-241451782704420),76052⟩ := by
  exact block_run (k := 320) (n := 64) run_4096_320 (by decide +kernel)
private theorem run_4096_448 : roll 4096 (seed 2214) 448 = ⟨(428893990,(-3570379363)),2478,(-244460441009991),79520⟩ := by
  exact block_run (k := 384) (n := 64) run_4096_384 (by decide +kernel)
private theorem run_4096_512 : roll 4096 (seed 2214) 512 = ⟨((-266544647),(-3500813230)),2517,(-244580134097296),80878⟩ := by
  exact block_run (k := 448) (n := 64) run_4096_448 (by decide +kernel)
private theorem run_4096_576 : roll 4096 (seed 2214) 576 = ⟨((-910771273),(-3305809434)),2557,(-247064843068666),84863⟩ := by
  exact block_run (k := 512) (n := 64) run_4096_512 (by decide +kernel)
private theorem run_4096_640 : roll 4096 (seed 2214) 640 = ⟨((-1484389114),(-3003163104)),2586,(-251995360661058),89319⟩ := by
  exact block_run (k := 576) (n := 64) run_4096_576 (by decide +kernel)
private theorem run_4096_704 : roll 4096 (seed 2214) 704 = ⟨((-1972723847),(-2612717404)),2620,(-253989297111375),90713⟩ := by
  exact block_run (k := 640) (n := 64) run_4096_640 (by decide +kernel)
private theorem run_4096_768 : roll 4096 (seed 2214) 768 = ⟨((-2365750676),(-2155349133)),2655,(-253974714281404),91640⟩ := by
  exact block_run (k := 704) (n := 64) run_4096_704 (by decide +kernel)
private theorem run_4096_832 : roll 4096 (seed 2214) 832 = ⟨((-2657854616),(-1652071283)),2691,(-257043764274948),93043⟩ := by
  exact block_run (k := 768) (n := 64) run_4096_768 (by decide +kernel)
private theorem run_4096_896 : roll 4096 (seed 2214) 896 = ⟨((-2847462758),(-1123267224)),2731,(-266389581392990),96600⟩ := by
  exact block_run (k := 832) (n := 64) run_4096_832 (by decide +kernel)
private theorem run_4096_960 : roll 4096 (seed 2214) 960 = ⟨((-2936584789),(-588063173)),2761,(-275346462445382),99891⟩ := by
  exact block_run (k := 896) (n := 64) run_4096_896 (by decide +kernel)
private theorem run_4096_1024 : roll 4096 (seed 2214) 1024 = ⟨((-2930294790),(-63838605)),2800,(-285424592000310),103510⟩ := by
  exact block_run (k := 960) (n := 64) run_4096_960 (by decide +kernel)
private theorem run_4096_1088 : roll 4096 (seed 2214) 1088 = ⟨((-2836183127),434130862),2832,(-296269004366812),107446⟩ := by
  exact block_run (k := 1024) (n := 64) run_4096_1024 (by decide +kernel)
private theorem run_4096_1152 : roll 4096 (seed 2214) 1152 = ⟨((-2663803021),892907640),2862,(-299941158606356),109193⟩ := by
  exact block_run (k := 1088) (n := 64) run_4096_1088 (by decide +kernel)
private theorem run_4096_1216 : roll 4096 (seed 2214) 1216 = ⟨((-2424131879),1302015571),2900,(-300912547477471),109981⟩ := by
  exact block_run (k := 1152) (n := 64) run_4096_1152 (by decide +kernel)
private theorem run_4096_1280 : roll 4096 (seed 2214) 1280 = ⟨((-2129063306),1653466587),2934,(-304057779797565),111546⟩ := by
  exact block_run (k := 1216) (n := 64) run_4096_1216 (by decide +kernel)
private theorem run_4096_1344 : roll 4096 (seed 2214) 1344 = ⟨((-1790941627),1941705361),2969,(-308126701131358),113813⟩ := by
  exact block_run (k := 1280) (n := 64) run_4096_1280 (by decide +kernel)
private theorem run_4096_1408 : roll 4096 (seed 2214) 1408 = ⟨((-1422147221),2163486945),3007,(-312897125466985),117024⟩ := by
  exact block_run (k := 1344) (n := 64) run_4096_1344 (by decide +kernel)
private theorem run_4096_1472 : roll 4096 (seed 2214) 1472 = ⟨((-1034737732),2317701797),3042,(-316491104947989),120156⟩ := by
  exact block_run (k := 1408) (n := 64) run_4096_1408 (by decide +kernel)
private theorem run_4096_1536 : roll 4096 (seed 2214) 1536 = ⟨((-640147486),2405161996),3075,(-318466550635565),122692⟩ := by
  exact block_run (k := 1472) (n := 64) run_4096_1472 (by decide +kernel)
private theorem run_4096_1600 : roll 4096 (seed 2214) 1600 = ⟨((-248945200),2428361003),3111,(-319375890400418),124984⟩ := by
  exact block_run (k := 1536) (n := 64) run_4096_1536 (by decide +kernel)
private theorem run_4096_1664 : roll 4096 (seed 2214) 1664 = ⟨(129351798,2391218201),3140,(-319540956801182),126256⟩ := by
  exact block_run (k := 1600) (n := 64) run_4096_1600 (by decide +kernel)
private theorem run_4096_1728 : roll 4096 (seed 2214) 1728 = ⟨(486410071,2298817952),3172,(-320602022303989),129533⟩ := by
  exact block_run (k := 1664) (n := 64) run_4096_1664 (by decide +kernel)
private theorem run_4096_1792 : roll 4096 (seed 2214) 1792 = ⟨(815163496,2157151273),3204,(-323514608841853),134121⟩ := by
  exact block_run (k := 1728) (n := 64) run_4096_1728 (by decide +kernel)
private theorem run_4096_1856 : roll 4096 (seed 2214) 1856 = ⟨(1109852653,1972867056),3235,(-331068609431398),142055⟩ := by
  exact block_run (k := 1792) (n := 64) run_4096_1792 (by decide +kernel)
private theorem run_4096_1920 : roll 4096 (seed 2214) 1920 = ⟨(1366025568,1753038027),3262,(-344464054433026),152950⟩ := by
  exact block_run (k := 1856) (n := 64) run_4096_1856 (by decide +kernel)
private theorem run_4096_1984 : roll 4096 (seed 2214) 1984 = ⟨(1580505430,1504945619),3297,(-363756375378272),166234⟩ := by
  exact block_run (k := 1920) (n := 64) run_4096_1920 (by decide +kernel)
private theorem run_4096_2048 : roll 4096 (seed 2214) 2048 = ⟨(1751330869,1235886579),3331,(-389160247880971),181643⟩ := by
  exact block_run (k := 1984) (n := 64) run_4096_1984 (by decide +kernel)
private theorem run_4096_2112 : roll 4096 (seed 2214) 2112 = ⟨(1877674288,953003116),3356,(-422929571114987),200376⟩ := by
  exact block_run (k := 2048) (n := 64) run_4096_2048 (by decide +kernel)
private theorem run_4096_2176 : roll 4096 (seed 2214) 2176 = ⟨(1959743323,663137578),3400,(-458116481559514),218902⟩ := by
  exact block_run (k := 2112) (n := 64) run_4096_2112 (by decide +kernel)
private theorem run_4096_2240 : roll 4096 (seed 2214) 2240 = ⟨(1998670279,372711658),3441,(-484705421031608),232513⟩ := by
  exact block_run (k := 2176) (n := 64) run_4096_2176 (by decide +kernel)
private theorem run_4096_2304 : roll 4096 (seed 2214) 2304 = ⟨(1996393809,87629736),3477,(-506079109874714),243387⟩ := by
  exact block_run (k := 2240) (n := 64) run_4096_2240 (by decide +kernel)
private theorem run_4096_2368 : roll 4096 (seed 2214) 2368 = ⟨(1955536697,(-186794776)),3511,(-526262696291753),253779⟩ := by
  exact block_run (k := 2304) (n := 64) run_4096_2304 (by decide +kernel)
private theorem run_4096_2432 : roll 4096 (seed 2214) 2432 = ⟨(1879283139,(-445891448)),3550,(-543556504281399),262963⟩ := by
  exact block_run (k := 2368) (n := 64) run_4096_2368 (by decide +kernel)
private theorem run_4096_2496 : roll 4096 (seed 2214) 2496 = ⟨(1771258279,(-685665031)),3583,(-556666069795034),270334⟩ := by
  exact block_run (k := 2432) (n := 64) run_4096_2432 (by decide +kernel)
private theorem run_4096_2560 : roll 4096 (seed 2214) 2560 = ⟨(1635412429,(-902809692)),3617,(-575236695017292),281403⟩ := by
  exact block_run (k := 2496) (n := 64) run_4096_2496 (by decide +kernel)
private theorem run_4096_2624 : roll 4096 (seed 2214) 2624 = ⟨(1475911888,(-1094707416)),3661,(-584270181366309),287337⟩ := by
  exact block_run (k := 2560) (n := 64) run_4096_2560 (by decide +kernel)
private theorem run_4096_2688 : roll 4096 (seed 2214) 2688 = ⟨(1297037745,(-1259412655)),3700,(-588040367216941),290204⟩ := by
  exact block_run (k := 2624) (n := 64) run_4096_2624 (by decide +kernel)
private theorem run_4096_2752 : roll 4096 (seed 2214) 2752 = ⟨(1103093849,(-1395625358)),3739,(-587648294867209),291137⟩ := by
  exact block_run (k := 2688) (n := 64) run_4096_2688 (by decide +kernel)
private theorem run_4096_2816 : roll 4096 (seed 2214) 2816 = ⟨(898324564,(-1502654408)),3776,(-584360980883617),294656⟩ := by
  exact block_run (k := 2752) (n := 64) run_4096_2752 (by decide +kernel)
private theorem run_4096_2880 : roll 4096 (seed 2214) 2880 = ⟨(686842792,(-1580373457)),3815,(-580525751621943),299735⟩ := by
  exact block_run (k := 2816) (n := 64) run_4096_2816 (by decide +kernel)
private theorem run_4096_2944 : roll 4096 (seed 2214) 2944 = ⟨(472568333,(-1629170964)),3851,(-576388002756171),307111⟩ := by
  exact block_run (k := 2880) (n := 64) run_4096_2880 (by decide +kernel)
private theorem run_4096_3008 : roll 4096 (seed 2214) 3008 = ⟨(259176546,(-1649896196)),3885,(-573497810897228),315057⟩ := by
  exact block_run (k := 2944) (n := 64) run_4096_2944 (by decide +kernel)
private theorem run_4096_3072 : roll 4096 (seed 2214) 3072 = ⟨(50056933,(-1643802648)),3917,(-572578016029283),320933⟩ := by
  exact block_run (k := 3008) (n := 64) run_4096_3008 (by decide +kernel)
private theorem run_4096_3136 : roll 4096 (seed 2214) 3136 = ⟨((-151718725),(-1612490338)),3950,(-572737222965373),324530⟩ := by
  exact block_run (k := 3072) (n := 64) run_4096_3072 (by decide +kernel)
private theorem run_4096_3200 : roll 4096 (seed 2214) 3200 = ⟨((-343419307),(-1557848126)),3987,(-573530447531182),327894⟩ := by
  exact block_run (k := 3136) (n := 64) run_4096_3136 (by decide +kernel)
private theorem run_4096_3264 : roll 4096 (seed 2214) 3264 = ⟨((-522669036),(-1481997135)),4025,(-575697067072199),333016⟩ := by
  exact block_run (k := 3200) (n := 64) run_4096_3200 (by decide +kernel)
private theorem run_4096_3328 : roll 4096 (seed 2214) 3328 = ⟨((-687454587),(-1387236129)),4061,(-579555235469742),339566⟩ := by
  exact block_run (k := 3264) (n := 64) run_4096_3264 (by decide +kernel)
private theorem run_4096_3392 : roll 4096 (seed 2214) 3392 = ⟨((-836125463),(-1275989611)),4101,(-587020774290125),349535⟩ := by
  exact block_run (k := 3328) (n := 64) run_4096_3328 (by decide +kernel)
private theorem run_4096_3456 : roll 4096 (seed 2214) 3456 = ⟨((-967388413),(-1150759111)),4136,(-596933156114791),360712⟩ := by
  exact block_run (k := 3392) (n := 64) run_4096_3392 (by decide +kernel)
private theorem run_4096_3520 : roll 4096 (seed 2214) 3520 = ⟨((-1080296646),(-1014078287)),4173,(-608573445770909),372250⟩ := by
  exact block_run (k := 3456) (n := 64) run_4096_3456 (by decide +kernel)
private theorem run_4096_3584 : roll 4096 (seed 2214) 3584 = ⟨((-1174234675),(-868471949)),4211,(-624010132520970),386107⟩ := by
  exact block_run (k := 3520) (n := 64) run_4096_3520 (by decide +kernel)
private theorem run_4096_3648 : roll 4096 (seed 2214) 3648 = ⟨((-1248899526),(-716419394)),4249,(-643607753787419),402448⟩ := by
  exact block_run (k := 3584) (n := 64) run_4096_3584 (by decide +kernel)
private theorem run_4096_3712 : roll 4096 (seed 2214) 3712 = ⟨((-1304279024),(-560322010)),4281,(-664779806729345),419216⟩ := by
  exact block_run (k := 3648) (n := 64) run_4096_3648 (by decide +kernel)
private theorem run_4096_3776 : roll 4096 (seed 2214) 3776 = ⟨((-1340627863),(-402475297)),4314,(-685136655742393),434794⟩ := by
  exact block_run (k := 3712) (n := 64) run_4096_3712 (by decide +kernel)
private theorem run_4096_3840 : roll 4096 (seed 2214) 3840 = ⟨((-1358442036),(-245045143)),4352,(-705801794029164),450282⟩ := by
  exact block_run (k := 3776) (n := 64) run_4096_3776 (by decide +kernel)
private theorem run_4096_3904 : roll 4096 (seed 2214) 3904 = ⟨((-1358432236),(-90048312)),4390,(-730085446822280),468331⟩ := by
  exact block_run (k := 3840) (n := 64) run_4096_3840 (by decide +kernel)
private theorem run_4096_3968 : roll 4096 (seed 2214) 3968 = ⟨((-1341496751),60663060),4424,(-755243924557691),487137⟩ := by
  exact block_run (k := 3904) (n := 64) run_4096_3904 (by decide +kernel)
private theorem run_4096_4032 : roll 4096 (seed 2214) 4032 = ⟨((-1308694281),205413165),4460,(-779362508180693),505512⟩ := by
  exact block_run (k := 3968) (n := 64) run_4096_3968 (by decide +kernel)
private theorem run_4096_4096 : roll 4096 (seed 2214) 4096 = ⟨((-1261217100),342710674),4495,(-803292258298858),524303⟩ := by
  exact block_run (k := 4032) (n := 64) run_4096_4032 (by decide +kernel)
private theorem run_4096_4160 : roll 4096 (seed 2214) 4160 = ⟨((-1200364936),471253597),4535,(-829667619035540),545919⟩ := by
  exact block_run (k := 4096) (n := 64) run_4096_4096 (by decide +kernel)
private theorem run_4096_4224 : roll 4096 (seed 2214) 4224 = ⟨((-1127519792),589931118),4566,(-853582064361011),566620⟩ := by
  exact block_run (k := 4160) (n := 64) run_4096_4160 (by decide +kernel)
private theorem run_4096_4288 : roll 4096 (seed 2214) 4288 = ⟨((-1044122081),697822766),4600,(-874585773428656),586131⟩ := by
  exact block_run (k := 4224) (n := 64) run_4096_4224 (by decide +kernel)
private theorem run_4096_4352 : roll 4096 (seed 2214) 4352 = ⟨((-951648106),794195123),4634,(-892464800668664),604199⟩ := by
  exact block_run (k := 4288) (n := 64) run_4096_4288 (by decide +kernel)
private theorem run_4096_4416 : roll 4096 (seed 2214) 4416 = ⟨((-851589191),878496473),4668,(-907844291042310),621429⟩ := by
  exact block_run (k := 4352) (n := 64) run_4096_4352 (by decide +kernel)
private theorem run_4096_4480 : roll 4096 (seed 2214) 4480 = ⟨((-745432504),950349609),4703,(-922594968228478),640065⟩ := by
  exact block_run (k := 4416) (n := 64) run_4096_4416 (by decide +kernel)
private theorem run_4096_4544 : roll 4096 (seed 2214) 4544 = ⟨((-634643634),1009543100),4734,(-934227142877978),657038⟩ := by
  exact block_run (k := 4480) (n := 64) run_4096_4480 (by decide +kernel)
private theorem run_4096_4608 : roll 4096 (seed 2214) 4608 = ⟨((-520650999),1056021319),4763,(-942051897253641),670709⟩ := by
  exact block_run (k := 4544) (n := 64) run_4096_4544 (by decide +kernel)
private theorem run_4096_4672 : roll 4096 (seed 2214) 4672 = ⟨((-404832109),1089873445),4802,(-947404251647323),682519⟩ := by
  exact block_run (k := 4608) (n := 64) run_4096_4608 (by decide +kernel)
private theorem run_4096_4736 : roll 4096 (seed 2214) 4736 = ⟨((-288501615),1111321704),4836,(-952208722448539),696571⟩ := by
  exact block_run (k := 4672) (n := 64) run_4096_4672 (by decide +kernel)
private theorem run_4096_4800 : roll 4096 (seed 2214) 4800 = ⟨((-172901143),1120709090),4860,(-954545715403429),706529⟩ := by
  exact block_run (k := 4736) (n := 64) run_4096_4736 (by decide +kernel)
private theorem run_4096_4864 : roll 4096 (seed 2214) 4864 = ⟨((-59190893),1118486722),4895,(-955065084543962),711150⟩ := by
  exact block_run (k := 4800) (n := 64) run_4096_4800 (by decide +kernel)
private theorem run_4096_4928 : roll 4096 (seed 2214) 4928 = ⟨(51557129,1105201079),4919,(-955156068614777),713921⟩ := by
  exact block_run (k := 4864) (n := 64) run_4096_4864 (by decide +kernel)
private theorem run_4096_4992 : roll 4096 (seed 2214) 4992 = ⟨(158364321,1081481220),4951,(-955518639824892),717498⟩ := by
  exact block_run (k := 4928) (n := 64) run_4096_4928 (by decide +kernel)
private theorem run_4096_5056 : roll 4096 (seed 2214) 5056 = ⟨(260349178,1048026199),4982,(-956684262682183),723123⟩ := by
  exact block_run (k := 4992) (n := 64) run_4096_4992 (by decide +kernel)
private theorem run_4096_5120 : roll 4096 (seed 2214) 5120 = ⟨(356729618,1005592755),5014,(-959391745398203),732061⟩ := by
  exact block_run (k := 5056) (n := 64) run_4096_5056 (by decide +kernel)
private theorem run_4096_5184 : roll 4096 (seed 2214) 5184 = ⟨(446824055,954983419),5043,(-963629798497050),742695⟩ := by
  exact block_run (k := 5120) (n := 64) run_4096_5120 (by decide +kernel)
private theorem run_4096_5248 : roll 4096 (seed 2214) 5248 = ⟨(530051275,897035128),5075,(-971220789341683),758402⟩ := by
  exact block_run (k := 5184) (n := 64) run_4096_5184 (by decide +kernel)
private theorem run_4096_5312 : roll 4096 (seed 2214) 5312 = ⟨(605929302,832608398),5114,(-979002986898504),772329⟩ := by
  exact block_run (k := 5248) (n := 64) run_4096_5248 (by decide +kernel)
private theorem run_4096_5376 : roll 4096 (seed 2214) 5376 = ⟨(674073297,762577178),5156,(-985170641949060),782199⟩ := by
  exact block_run (k := 5312) (n := 64) run_4096_5312 (by decide +kernel)
private theorem run_4096_5440 : roll 4096 (seed 2214) 5440 = ⟨(734192645,687819349),5196,(-989590955265172),788694⟩ := by
  exact block_run (k := 5376) (n := 64) run_4096_5376 (by decide +kernel)
private theorem run_4096_5504 : roll 4096 (seed 2214) 5504 = ⟨(786087322,609207991),5229,(-993630441930098),794190⟩ := by
  exact block_run (k := 5440) (n := 64) run_4096_5440 (by decide +kernel)
private theorem run_4096_5568 : roll 4096 (seed 2214) 5568 = ⟨(829643650,527603387),5267,(-996211222707125),797587⟩ := by
  exact block_run (k := 5504) (n := 64) run_4096_5504 (by decide +kernel)
private theorem run_4096_5632 : roll 4096 (seed 2214) 5632 = ⟨(864829543,443845796),5300,(-999787160456978),801987⟩ := by
  exact block_run (k := 5568) (n := 64) run_4096_5568 (by decide +kernel)
private theorem run_4096_5696 : roll 4096 (seed 2214) 5696 = ⟨(891689326,358748986),5335,(-1003379756593293),806268⟩ := by
  exact block_run (k := 5632) (n := 64) run_4096_5632 (by decide +kernel)
private theorem run_4096_5760 : roll 4096 (seed 2214) 5760 = ⟨(910338263,273094563),5370,(-1006749553477548),810199⟩ := by
  exact block_run (k := 5696) (n := 64) run_4096_5696 (by decide +kernel)
private theorem run_4096_5824 : roll 4096 (seed 2214) 5824 = ⟨(920956792,187627010),5400,(-1011925410931616),816035⟩ := by
  exact block_run (k := 5760) (n := 64) run_4096_5760 (by decide +kernel)
private theorem run_4096_5888 : roll 4096 (seed 2214) 5888 = ⟨(923784648,103049493),5432,(-1019969422998878),824942⟩ := by
  exact block_run (k := 5824) (n := 64) run_4096_5824 (by decide +kernel)
private theorem run_4096_5952 : roll 4096 (seed 2214) 5952 = ⟨(919114854,20020355),5476,(-1026143883006238),831827⟩ := by
  exact block_run (k := 5888) (n := 64) run_4096_5888 (by decide +kernel)
private theorem run_4096_6016 : roll 4096 (seed 2214) 6016 = ⟨(907287739,(-60849692)),5512,(-1028896362201998),835029⟩ := by
  exact block_run (k := 5952) (n := 64) run_4096_5952 (by decide +kernel)
private theorem run_4096_6080 : roll 4096 (seed 2214) 6080 = ⟨(888684934,(-138999762)),5548,(-1032057297153103),838739⟩ := by
  exact block_run (k := 6016) (n := 64) run_4096_6016 (by decide +kernel)
private theorem run_4096_6144 : roll 4096 (seed 2214) 6144 = ⟨(863723488,(-213920336)),5578,(-1035341655817349),842682⟩ := by
  exact block_run (k := 6080) (n := 64) run_4096_6080 (by decide +kernel)
private theorem run_4096_6208 : roll 4096 (seed 2214) 6208 = ⟨(832850121,(-285154276)),5619,(-1038210340644765),846242⟩ := by
  exact block_run (k := 6144) (n := 64) run_4096_6144 (by decide +kernel)
private theorem run_4096_6272 : roll 4096 (seed 2214) 6272 = ⟨(796535632,(-352297290)),5655,(-1038885700394581),847560⟩ := by
  exact block_run (k := 6208) (n := 64) run_4096_6208 (by decide +kernel)
private theorem run_4096_6336 : roll 4096 (seed 2214) 6336 = ⟨(755269542,(-414997896)),5693,(-1038689513933860),848226⟩ := by
  exact block_run (k := 6272) (n := 64) run_4096_6272 (by decide +kernel)
private theorem run_4096_6400 : roll 4096 (seed 2214) 6400 = ⟨(709554970,(-472956963)),5732,(-1036329214107889),851655⟩ := by
  exact block_run (k := 6336) (n := 64) run_4096_6336 (by decide +kernel)
private theorem run_4096_6464 : roll 4096 (seed 2214) 6464 = ⟨(659903752,(-525926843)),5766,(-1033322907021043),856237⟩ := by
  exact block_run (k := 6400) (n := 64) run_4096_6400 (by decide +kernel)
private theorem run_4096_6528 : roll 4096 (seed 2214) 6528 = ⟨(606831879,(-573710138)),5799,(-1030875306456543),860278⟩ := by
  exact block_run (k := 6464) (n := 64) run_4096_6464 (by decide +kernel)
private theorem run_4096_6592 : roll 4096 (seed 2214) 6592 = ⟨(550855219,(-616158136)),5832,(-1029296519659676),863195⟩ := by
  exact block_run (k := 6528) (n := 64) run_4096_6528 (by decide +kernel)
private theorem run_4096_6656 : roll 4096 (seed 2214) 6656 = ⟨(492485553,(-653169000)),5868,(-1028059144509966),865758⟩ := by
  exact block_run (k := 6592) (n := 64) run_4096_6592 (by decide +kernel)
private theorem run_4096_6720 : roll 4096 (seed 2214) 6720 = ⟨(432226915,(-684685669)),5900,(-1028009864863304),866900⟩ := by
  exact block_run (k := 6656) (n := 64) run_4096_6656 (by decide +kernel)
private theorem run_4096_6784 : roll 4096 (seed 2214) 6784 = ⟨(370572293,(-710693598)),5937,(-1027843015942734),867667⟩ := by
  exact block_run (k := 6720) (n := 64) run_4096_6720 (by decide +kernel)
private theorem run_4096_6848 : roll 4096 (seed 2214) 6848 = ⟨(308000613,(-731218303)),5970,(-1027935115386004),868556⟩ := by
  exact block_run (k := 6784) (n := 64) run_4096_6784 (by decide +kernel)
private theorem run_4096_6912 : roll 4096 (seed 2214) 6912 = ⟨(244974066,(-746322771)),6004,(-1028268224923944),870025⟩ := by
  exact block_run (k := 6848) (n := 64) run_4096_6848 (by decide +kernel)
private theorem run_4096_6976 : roll 4096 (seed 2214) 6976 = ⟨(181935739,(-756104798)),6040,(-1028121299263425),871129⟩ := by
  exact block_run (k := 6912) (n := 64) run_4096_6912 (by decide +kernel)
private theorem run_4096_7040 : roll 4096 (seed 2214) 7040 = ⟨(119307570,(-760694220)),6076,(-1028103824274696),871721⟩ := by
  exact block_run (k := 6976) (n := 64) run_4096_6976 (by decide +kernel)
private theorem run_4096_7104 : roll 4096 (seed 2214) 7104 = ⟨(57488594,(-760250089)),6114,(-1027839391673828),874952⟩ := by
  exact block_run (k := 7040) (n := 64) run_4096_7040 (by decide +kernel)
private theorem run_4096_7168 : roll 4096 (seed 2214) 7168 = ⟨((-3146509),(-754957882)),6150,(-1027761047704870),878291⟩ := by
  exact block_run (k := 7104) (n := 64) run_4096_7104 (by decide +kernel)
private theorem run_4096_7232 : roll 4096 (seed 2214) 7232 = ⟨((-62248616),(-745026654)),6188,(-1027910321866918),882871⟩ := by
  exact block_run (k := 7168) (n := 64) run_4096_7168 (by decide +kernel)
private theorem run_4096_7296 : roll 4096 (seed 2214) 7296 = ⟨((-119495071),(-730686260)),6219,(-1028299714472974),887427⟩ := by
  exact block_run (k := 7232) (n := 64) run_4096_7232 (by decide +kernel)
private theorem run_4096_7360 : roll 4096 (seed 2214) 7360 = ⟨((-174590353),(-712184593)),6259,(-1029169893936709),893422⟩ := by
  exact block_run (k := 7296) (n := 64) run_4096_7296 (by decide +kernel)
private theorem run_4096_7424 : roll 4096 (seed 2214) 7424 = ⟨((-227266500),(-689784878)),6299,(-1030913105118249),902209⟩ := by
  exact block_run (k := 7360) (n := 64) run_4096_7360 (by decide +kernel)
private theorem run_4096_7488 : roll 4096 (seed 2214) 7488 = ⟨((-277283345),(-663763073)),6337,(-1033738112136360),913601⟩ := by
  exact block_run (k := 7424) (n := 64) run_4096_7424 (by decide +kernel)
private theorem run_4096_7552 : roll 4096 (seed 2214) 7552 = ⟨((-324428479),(-634405322)),6375,(-1038386241897740),929226⟩ := by
  exact block_run (k := 7488) (n := 64) run_4096_7488 (by decide +kernel)
private theorem run_4096_7616 : roll 4096 (seed 2214) 7616 = ⟨((-368517120),(-602005543)),6409,(-1043421964998650),943969⟩ := by
  exact block_run (k := 7552) (n := 64) run_4096_7552 (by decide +kernel)
private theorem run_4096_7680 : roll 4096 (seed 2214) 7680 = ⟨((-409391701),(-566863096)),6446,(-1049635673469836),960129⟩ := by
  exact block_run (k := 7616) (n := 64) run_4096_7616 (by decide +kernel)
private theorem run_4096_7744 : roll 4096 (seed 2214) 7744 = ⟨((-446921400),(-529280568)),6485,(-1057131210314179),977805⟩ := by
  exact block_run (k := 7680) (n := 64) run_4096_7680 (by decide +kernel)
private theorem run_4096_7808 : roll 4096 (seed 2214) 7808 = ⟨((-481001465),(-489561711)),6521,(-1066417854202159),998009⟩ := by
  exact block_run (k := 7744) (n := 64) run_4096_7744 (by decide +kernel)
private theorem run_4096_7872 : roll 4096 (seed 2214) 7872 = ⟨((-511552426),(-448009481)),6562,(-1076928045218457),1019366⟩ := by
  exact block_run (k := 7808) (n := 64) run_4096_7808 (by decide +kernel)
private theorem run_4096_7936 : roll 4096 (seed 2214) 7936 = ⟨((-538519193),(-404924217)),6602,(-1090563092133867),1045506⟩ := by
  exact block_run (k := 7872) (n := 64) run_4096_7872 (by decide +kernel)
private theorem run_4096_8000 : roll 4096 (seed 2214) 8000 = ⟨((-561870095),(-360601967)),6635,(-1105223813136034),1072348⟩ := by
  exact block_run (k := 7936) (n := 64) run_4096_7936 (by decide +kernel)
private theorem run_4096_8064 : roll 4096 (seed 2214) 8064 = ⟨((-581595762),(-315332925)),6672,(-1119949720459683),1098286⟩ := by
  exact block_run (k := 8000) (n := 64) run_4096_8000 (by decide +kernel)
private theorem run_4096_8128 : roll 4096 (seed 2214) 8128 = ⟨((-597708005),(-269400018)),6709,(-1136570521521259),1126653⟩ := by
  exact block_run (k := 8064) (n := 64) run_4096_8064 (by decide +kernel)
private theorem run_4096_8192 : roll 4096 (seed 2214) 8192 = ⟨((-610238596),(-223077632)),6742,(-1154107743656237),1155876⟩ := by
  exact block_run (k := 8128) (n := 64) run_4096_8128 (by decide +kernel)
private theorem sums_4096 :
    (∑ k ∈ range 8192, err (4096+k)*(approx 4096 k).1) = -1154107743656237 ∧
    (∑ k ∈ range 8192, (|err (4096+k)|+3)) = 1155876 := by
  obtain ⟨_,_,h₁,h₂⟩ := rolled_stats 4096 8192 2214 (by decide) initial_4096
  rw [run_4096_8192] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩
end Complementary


namespace Complementary
open OMA.S_oeis_a299636 Complex Finset Set MeasureTheory

private lemma sum_window (s : ℂ) (hs : ‖s-z0‖ ≤ 1/100000) (L K : ℕ)
    (hL : 4096 ≤ L) (hK : K ≤ 8192) (W M : ℤ)
    (hW : (∑ k ∈ range K, err (L+k)*(approx L k).1) = W)
    (hM : (∑ k ∈ range K, (|err (L+k)|+3)) = M) :
    (∫ v in grid L 0..grid L K, (Q (L*v):ℂ)*weight s v).re ≤
      (W:ℝ)/(11*S*L)+(3/20)*(M:ℝ)/(11*L) := by
  have Lp : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  let f (v : ℝ) := (Q (L*v):ℂ)*weight s v
  have hint (k : ℕ) : IntervalIntegrable f volume (grid L k) (grid L (k+1)) := by
    have hl := grid_step (L := L) (by omega) k
    let g (v : ℝ) := ((B (L+k):ℝ)-6*L*v/11:ℂ)*weight s v
    have hg : ContinuousOn g (Icc (grid L k) (grid L (k+1))) := by
      apply ContinuousOn.mul
      · dsimp; fun_prop
      · apply weight_cont s _ hl.le
        unfold grid; positivity
    apply (hg.intervalIntegrable_of_Icc hl.le).congr_uIoo
    rw [uIoo_of_le hl.le]
    intro v hv
    have h₁ := (div_lt_iff₀ Lp).mp hv.1
    have h₂ := (lt_div_iff₀ Lp).mp hv.2
    have H : Q (L*v) = (B (L+k):ℝ)-6*L*v/11 := by
      apply Q_linear <;> push_cast at * <;> linarith
    dsimp [f,g]; rw [H]; push_cast; ring
  have split := intervalIntegral.sum_integral_adjacent_intervals (a := grid L) (n := K) (fun k _ ↦ hint k)
  change (∫ v in grid L 0..grid L K, f v).re ≤ _
  rw [← split,Complex.re_sum]
  have hc (k : ℕ) (hk : k<K) :
      (∫ v in grid L k..grid L (k+1), f v).re ≤
        ((err (L+k)*(approx L k).1:ℤ):ℝ)/(11*S*L) +
        (3/20)*((|err (L+k)|+3:ℤ):ℝ)/(11*L) := by
    have he := cell hs hL k (by omega)
    dsimp only at he
    have H := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).2
    change (∫ v in grid L k..grid L (k+1), f v).re ≤ _
    rw [Complex.sub_re] at H
    have hn : ((err (L+k):ℂ) * scaled (approx L k) / (11*L)).re =
        ((err (L+k)*(approx L k).1:ℤ):ℝ)/(11*S*L) := by
      rw [show (11*(L:ℂ))=((11*L:ℕ):ℂ) by push_cast; ring,Complex.div_natCast_re,
        Complex.mul_re]; simp [scaled,S]; ring
    rw [hn] at H
    push_cast; push_cast at H; linarith
  apply (Finset.sum_le_sum fun k hk ↦ hc k (mem_range.mp hk)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,← Finset.mul_sum,
    ← Int.cast_sum,← Int.cast_sum,hW,hM]

private theorem unbounded : ¬ ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |Q x| ≤ M := by
  intro hQ
  obtain ⟨s,hs,hz⟩ := characteristic_root
  change ‖s-z0‖ ≤ _ at hs
  have sr : 0.73 < s.re := by
    have hr := (abs_le.mp ((Complex.abs_re_le_norm (s-z0)).trans hs)).1
    rw [Complex.sub_re,z0_spec.1] at hr; linarith
  have hu := discrepancy_window_bound Q 12288 s (by norm_num) (by linarith) Q_measurable hQ
    (fun x hx ↦ by obtain ⟨l,u⟩ := Q_scale x hx.le; exact abs_le.mpr ⟨l,by linarith⟩) hz
  let z₂ := ∫ v in (1:ℝ)..2, (Q (6144*v):ℂ)*weight s v
  let z₃ := ∫ v in (1:ℝ)..3, (Q (4096*v):ℂ)*weight s v
  have Hb : ‖z₂+z₃‖ ≤ 3/s.re := by
    have eq₂ (v : ℝ) : 12288*v/2=6144*v := by ring
    have eq₃ (v : ℝ) : 12288*v/3=4096*v := by ring
    simpa only [eq₂,eq₃,z₂,z₃,weight] using hu
  have h₂ := sum_window s hs 6144 6144 (by decide) (by decide) _ _ sums_6144.1 sums_6144.2
  have h₃ := sum_window s hs 4096 8192 (by decide) (by decide) _ _ sums_4096.1 sums_4096.2
  norm_num [grid,S] at h₂ h₃
  have H₂ : z₂.re ≤ -5.28+0.15*14.42 := by dsimp [z₂]; linarith
  have H₃ : z₃.re ≤ -5.96+0.15*25.66 := by dsimp [z₃]; linarith
  have H := (abs_le.mp (Complex.abs_re_le_norm (z₂+z₃))).1
  rw [Complex.add_re] at H
  have h' : 3/s.re < 4.11 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

theorem result : OMA.S_oeis_a299636.Statement := by
  intro i K
  obtain ⟨hlo,hhi⟩ := two_sided unbounded
  obtain ⟨m,hm⟩ := hlo (K+20)
  obtain ⟨n,hn⟩ := hhi (K+20)
  fin_cases i
  · refine ⟨m+1,n+1,?_,?_⟩
    · change 3*(a (m+1):ℤ)-11*(m+1:ℕ) < -K
      have h := (stepA m).2
      omega
    · change K < 3*(a (n+1):ℤ)-11*(n+1:ℕ)
      have h := (stepA n).1
      omega
  · exact ⟨m,n,by change 6*(b m:ℤ)-11*m < -K; omega,by change K<6*(b n:ℤ)-11*n; omega⟩
  · refine ⟨m,n+1,?_,?_⟩
    · change 2*(c m:ℤ)-11*m < -K
      have h : c m ≤ 3*b m := by cases m with
        | zero => decide
        | succ m => exact (boundsC m).2.le
      omega
    · change K < 2*(c (n+1):ℤ)-11*(n+1:ℕ)
      have h := (boundsC n).1
      omega

end Complementary

theorem OMA.solution : type_of% @OMA.S_oeis_a299636.main := Complementary.result