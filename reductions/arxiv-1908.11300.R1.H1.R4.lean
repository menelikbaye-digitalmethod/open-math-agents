import OMAReductions.R_arxiv_1908_11300_R1


namespace DistinctOddGDL

open OMA.S_arxiv_1908_11300

/-!
The transport lemmas below are adapted from the accepted reduction
arxiv-1908.11300.R1 in the Apache-2.0 Left to Solve repository.
-/

lemma card_vert (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

lemma hasGDL_of_nat {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ)) :
    HasGDL ks := by
  let g : Vert ks → Fin (Fintype.card (Vert ks)) :=
    fun v => ⟨f v, by rw [card_vert]; exact hbound v⟩
  have hg : Function.Injective g := fun u v h => hinj (congrArg Fin.val h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, ?_⟩
  intro u v h
  exact hdiff h

lemma nat_of_hasGDL {ks : List ℕ} (h : HasGDL ks) :
    ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
      Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ) := by
  rcases h with ⟨e, he⟩
  refine ⟨fun v => (e v : ℕ), ?_, ?_, ?_⟩
  · intro v; rw [← card_vert]; exact (e v).isLt
  · intro u v huv; exact e.injective (Fin.ext huv)
  · exact he

lemma finRotate_val {n : ℕ} (j : Fin n) :
    (finRotate n j : ℕ) = if j.1 + 1 < n then j.1 + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      rw [finRotate_apply, Fin.val_add_one]
      have hj : j.1 < m' + 2 := j.2
      by_cases h : j.1 + 1 < m' + 2
      · rw [if_pos h]
        have hne : j ≠ Fin.last (m' + 1) := by
          intro heq
          have : j.1 = m' + 1 := by simpa [Fin.val_last] using congrArg Fin.val heq
          omega
        rw [if_neg hne]
      · rw [if_neg h]
        have heq : j = Fin.last (m' + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        rw [if_pos heq]

lemma finRotate_cast {m n : ℕ} (h : m = n) (j : Fin m) :
    (finRotate m j).cast h = finRotate n (j.cast h) := by
  subst h; rfl

lemma perm_equiv {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    ∃ e : Fin ks₁.length ≃ Fin ks₂.length, ∀ i, ks₂[e i] = ks₁[i] := by
  induction hp with
  | nil =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      (finSuccEquiv l₁.length).trans
        ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp [e']
    · intro j
      simp only [e', Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_symm_some, Fin.getElem_fin, Fin.val_succ,
        List.getElem_cons_succ]
      exact he j
  | swap x y l =>
    let i0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let i1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap i0 i1
    refine ⟨e, fun i => ?_⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 =>
      have h : (e ⟨0, hn⟩).1 = 1 := congrArg Fin.val (Equiv.swap_apply_left i0 i1)
      simp only [Fin.getElem_fin, h]; rfl
    | 1 =>
      have h : (e ⟨1, hn⟩).1 = 0 := congrArg Fin.val (Equiv.swap_apply_right i0 i1)
      simp only [Fin.getElem_fin, h]; rfl
    | n + 2 =>
      have h0 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ i0 := by
        intro h; have := congrArg Fin.val h; simp [i0] at this
      have h1 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ i1 := by
        intro h; have := congrArg Fin.val h; simp [i1] at this
      have h : (e ⟨n + 2, hn⟩).1 = n + 2 := congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
      simp only [Fin.getElem_fin, h]; rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => by simp [he₂, he₁]⟩

lemma hasGDL_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) (h : HasGDL ks₁) :
    HasGDL ks₂ := by
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  rcases perm_equiv hp.symm with ⟨e, he⟩
  let V : Vert ks₂ → Vert ks₁ := fun v => ⟨e v.1, v.2.cast (he v.1).symm⟩
  have hV_inj : Function.Injective V := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hi : e i₁ = e i₂ := congrArg Sigma.fst hEq
    have hi' : i₁ = i₂ := e.injective hi
    subst hi'
    have hj : j₁.cast (he i₁).symm = j₂.cast (he i₁).symm := eq_of_heq (Sigma.mk.inj hEq).2
    have hj' : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hj)
    subst hj'; rfl
  have hV_next : ∀ v, V (next v) = next (V v) := by
    intro ⟨i, j⟩
    simp only [V, next]
    exact Sigma.ext rfl (heq_of_eq (finRotate_cast (he i).symm j))
  refine hasGDL_of_nat (fun v => f (V v)) ?_ (hinj.comp hV_inj) ?_
  · intro v
    rw [← hp.sum_eq]
    exact hbound (V v)
  · intro u v huv
    apply hV_inj
    apply hdiff
    simpa [hV_next] using huv

lemma singleton_vertices (k : ℕ) :
    ∃ e : Vert [k] ≃ Fin k, ∀ v, e (next v) = finRotate k (e v) := by
  let proj : Vert [k] → Fin k := fun ⟨i, j⟩ =>
    j.cast (by have iz : i = 0 := Fin.eq_zero i; subst i; rfl)
  let embed : Fin k → Vert [k] := fun j => ⟨0, j⟩
  refine ⟨⟨proj, embed, ?_, ?_⟩, ?_⟩
  · rintro ⟨i, j⟩
    have iz : i = 0 := Fin.eq_zero i
    subst i
    rfl
  · intro j
    rfl
  · rintro ⟨i, j⟩
    have iz : i = 0 := Fin.eq_zero i
    subst i
    rfl

end DistinctOddGDL


namespace DistinctOddGDL

open OMA.S_arxiv_1908_11300

/-- A terminal cycle can be labelled with at most one sign of each absolute
difference smaller than half its length. -/
private theorem naturalBase (M : ℕ) (hM : 2 ≤ M) :
    ∃ f : ℕ → ℕ,
      let D : ℕ → ℤ := fun i => (f (if i < 2 * M then i + 1 else 0) : ℤ) - (f i : ℕ)
      (∀ i ≤ 2 * M, f i < 2 * M + 1) ∧
      (∀ i ≤ 2 * M, ∀ j ≤ 2 * M, f i = f j → i = j) ∧
      (∀ i ≤ 2 * M, ∀ j ≤ 2 * M, D i = D j → i = j) ∧
      (∀ d : ℕ, 0 < d → d < M → ∀ i ≤ 2 * M, ∀ j ≤ 2 * M,
        D i = (d : ℤ) → D j ≠ -(d : ℤ)) := by
  let z : ℕ → ℕ := fun j => if j % 2 = 0 then j / 2 else 2 * M - j / 2
  let E : ℕ → ℤ := fun j => (z (j + 1) : ℤ) - (z j : ℕ)
  have zBound (j : ℕ) (hj : j ≤ 2 * M) : z j < 2 * M + 1 := by
    simp only [z]
    split_ifs <;> omega
  have zInject (i : ℕ) (hi : i ≤ 2 * M) (j : ℕ) (hj : j ≤ 2 * M)
      (h : z i = z j) : i = j := by
    simp only [z] at h
    split_ifs at h <;> omega
  have zZero : z 0 = 0 := by simp [z]
  have zLast : z (2 * M) = M := by
    simp only [z]
    split_ifs <;> omega
  have step (j : ℕ) (hj : j < 2 * M) :
      E j = if j % 2 = 0 then ((2 * M - j : ℕ) : ℤ) else -((2 * M - j : ℕ) : ℤ) := by
    simp only [E, z]
    split_ifs <;> omega
  have stepAbs (j : ℕ) (hj : j < 2 * M) : (E j).natAbs = 2 * M - j := by
    rw [step j hj]
    split <;> simp
  by_cases even : M % 2 = 0
  · let D : ℕ → ℤ := fun i => (z (if i < 2 * M then i + 1 else 0) : ℤ) - (z i : ℕ)
    have reg (i : ℕ) (hi : i < 2 * M) : D i = E i := by simp [D, E, hi]
    have close : D (2 * M) = -(M : ℤ) := by simp [D, zZero, zLast]
    have differs (i : ℕ) (hi : i < 2 * M) : D i ≠ D (2 * M) := by
      intro h
      have abs := congrArg Int.natAbs h
      rw [reg i hi, stepAbs i hi, close, Int.natAbs_neg, Int.natAbs_natCast] at abs
      have eq : i = M := by omega
      subst i
      rw [reg M hi, step M hi, if_pos even, close] at h
      omega
    refine ⟨z, zBound, zInject, ?_, ?_⟩
    · intro i hi j hj eq
      change D i = D j at eq
      by_cases hi' : i < 2 * M
      · by_cases hj' : j < 2 * M
        · have abs := congrArg Int.natAbs eq
          rw [reg i hi', reg j hj', stepAbs i hi', stepAbs j hj'] at abs
          omega
        · have ej : j = 2 * M := by omega
          exact (differs i hi' (ej ▸ eq)).elim
      · have ei : i = 2 * M := by omega
        by_cases hj' : j < 2 * M
        · exact (differs j hj' (ei ▸ eq.symm)).elim
        · omega
    · intro d hd hdm i hi j hj eq ne
      change D i = (d : ℤ) at eq
      change D j = -(d : ℤ) at ne
      have hi' : i < 2 * M := by
        by_contra! h
        have e : i = 2 * M := by omega
        rw [e, close] at eq
        omega
      have hj' : j < 2 * M := by
        by_contra! h
        have e : j = 2 * M := by omega
        rw [e, close] at ne
        omega
      have ai := congrArg Int.natAbs eq
      have aj := congrArg Int.natAbs ne
      rw [reg i hi', stepAbs i hi', Int.natAbs_natCast] at ai
      rw [reg j hj', stepAbs j hj', Int.natAbs_neg, Int.natAbs_natCast] at aj
      have e : i = j := by omega
      rw [e] at eq
      omega
  by_cases three : M = 3
  · subst M
    let f : ℕ → ℕ := fun i => ([0, 4, 1, 6, 2, 3, 5] : List ℕ)[i]?.getD 0
    let D : ℕ → ℤ := fun i => (f (if i < 6 then i + 1 else 0) : ℤ) - (f i : ℕ)
    have bound : ∀ i : Fin 7, f i.val < 7 := by decide
    have inject : ∀ i j : Fin 7, f i.val = f j.val → i = j := by decide
    have diffInject : ∀ i j : Fin 7, D i.val = D j.val → i = j := by decide
    have sign : ∀ (d : Fin 3) (i j : Fin 7), 0 < d.val →
        D i.val = (d.val : ℤ) → D j.val ≠ -(d.val : ℤ) := by decide
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact bound ⟨i, by omega⟩
    · intro i hi j hj h
      exact congrArg Fin.val (inject ⟨i, by omega⟩ ⟨j, by omega⟩ h)
    · intro i hi j hj h
      exact congrArg Fin.val (diffInject ⟨i, by omega⟩ ⟨j, by omega⟩ h)
    · intro d hd hdm i hi j hj h
      exact sign ⟨d, hdm⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ hd h
  -- For odd M ≥ 5, reverse the portion from position 2 through position 2q.
  let q := if ((M + 1) / 2) % 2 = 0 then (M + 1) / 2 + 1 else (M + 1) / 2
  have qOdd : q % 2 = 1 := by
    simp only [q]
    split_ifs <;> omega
  have qLow : (M + 1) / 2 ≤ q := by
    simp only [q]
    split_ifs <;> omega
  have qHigh : q ≤ M - 2 := by
    simp only [q]
    split_ifs <;> omega
  have qThree : 3 ≤ q := by omega
  have middle : M < 2 * q := by omega
  have qSmall : 2 * q < 2 * M := by omega
  let reverse : ℕ → ℕ := fun i => if 2 ≤ i ∧ i ≤ 2 * q then 2 * q + 2 - i else i
  have reverseInv : Function.Involutive reverse := by
    intro i
    by_cases hi : 2 ≤ i ∧ i ≤ 2 * q
    · have hrev : reverse i = 2 * q + 2 - i := if_pos hi
      rw [hrev]
      simp only [reverse, if_pos (show 2 ≤ 2 * q + 2 - i ∧ 2 * q + 2 - i ≤ 2 * q by omega)]
      omega
    · have hrev : reverse i = i := if_neg hi
      rw [hrev, hrev]
  have reverseBound (i : ℕ) (hi : i ≤ 2 * M) : reverse i ≤ 2 * M := by
    simp only [reverse]
    split_ifs <;> omega
  let f : ℕ → ℕ := fun i => z (reverse i)
  let D : ℕ → ℤ := fun i => (f (if i < 2 * M then i + 1 else 0) : ℤ) - (f i : ℕ)
  have atZero : f 0 = 0 := by simpa [f, reverse] using zZero
  have atLast : f (2 * M) = M := by
    change z (reverse (2 * M)) = M
    have lastFixed : reverse (2 * M) = 2 * M :=
      if_neg (show ¬ (2 ≤ 2 * M ∧ 2 * M ≤ 2 * q) by omega)
    rwa [lastFixed]
  have atOne : f 1 = 2 * M := by simp [f, reverse, z]
  have atTwo : f 2 = q := by
    simp only [f, reverse, z]
    split_ifs <;> omega
  have atEnd : f (2 * q) = 1 := by
    simp only [f, reverse, z]
    split_ifs <;> omega
  have afterEnd : f (2 * q + 1) = 2 * M - q := by
    simp only [f, reverse, z]
    split_ifs <;> omega
  have first : D 1 = -((2 * M - q : ℕ) : ℤ) := by
    simp only [D, if_pos (show 1 < 2 * M by omega), show 1 + 1 = 2 by decide, atTwo, atOne]
    omega
  have last : D (2 * q) = ((2 * M - q - 1 : ℕ) : ℤ) := by
    simp only [D, if_pos qSmall, afterEnd, atEnd]
    omega
  have close : D (2 * M) = -(M : ℤ) := by simp [D, atZero, atLast]
  -- Apart from the two cut arcs and the closing arc, each new arc corresponds
  -- to a unique old zigzag arc, possibly with its orientation reversed.
  let edge : ℕ → ℕ := fun i => if 2 ≤ i ∧ i < 2 * q then 2 * q + 1 - i else i
  have edgeInv : Function.Involutive edge := by
    intro i
    by_cases hi : 2 ≤ i ∧ i < 2 * q
    · have he : edge i = 2 * q + 1 - i := if_pos hi
      rw [he]
      simp only [edge, if_pos (show 2 ≤ 2 * q + 1 - i ∧ 2 * q + 1 - i < 2 * q by omega)]
      omega
    · have he : edge i = i := if_neg hi
      rw [he, he]
  have edgeBound {i : ℕ} (hi : i < 2 * M) : edge i < 2 * M := by
    simp only [edge]
    split_ifs <;> omega
  let exceptional : ℕ → Prop := fun i => i = 1 ∨ i = 2 * q ∨ i = 2 * M
  have regular {i : ℕ} (hi : i ≤ 2 * M) (hr : ¬ exceptional i) :
      D i = if 2 ≤ i ∧ i < 2 * q then -E (edge i) else E (edge i) := by
    change ¬ (i = 1 ∨ i = 2 * q ∨ i = 2 * M) at hr
    have hlt : i < 2 * M := by omega
    by_cases inBand : 2 ≤ i ∧ i < 2 * q
    · have h1 : reverse i = edge i + 1 := by
        simp only [reverse, edge, if_pos inBand,
          if_pos (show 2 ≤ i ∧ i ≤ 2 * q by omega)]
        omega
      have h2 : reverse (i + 1) = edge i := by
        simp only [reverse, edge, if_pos inBand,
          if_pos (show 2 ≤ i + 1 ∧ i + 1 ≤ 2 * q by omega)]
        omega
      simp only [D, if_pos hlt, if_pos inBand, f, h1, h2, E]
      omega
    · have h1 : reverse i = i := if_neg (by omega)
      have h2 : reverse (i + 1) = i + 1 := if_neg (by omega)
      simp [D, if_pos hlt, f, h1, h2, E, edge, inBand]
  have regularAbs {i : ℕ} (hi : i ≤ 2 * M) (hr : ¬ exceptional i) :
      (D i).natAbs = 2 * M - edge i := by
    have hi' : i < 2 * M := by
      have hn : i ≠ 2 * M := fun h => hr (Or.inr (Or.inr h))
      omega
    rw [regular hi hr]
    split <;> simp only [Int.natAbs_neg, stepAbs _ (edgeBound hi')]
  have regularAt {i j : ℕ} (hi : i ≤ 2 * M) (hr : ¬ exceptional i)
      (hij : edge i = j) (hj : 2 ≤ j ∧ j < 2 * q) : D i = -E j := by
    have inBand : 2 ≤ i ∧ i < 2 * q := by
      by_contra h
      have same : i = j := by simpa [edge, h] using hij
      exact h (by simpa [same] using hj)
    rw [regular hi hr, if_pos inBand, hij]
  have firstAbs : (D 1).natAbs = 2 * M - q := by simp [first]
  have lastAbs : (D (2 * q)).natAbs = 2 * M - q - 1 := by simp [last]
  have closeAbs : (D (2 * M)).natAbs = M := by simp [close]
  have exceptionalLarge {i : ℕ} (hi : exceptional i) : M ≤ (D i).natAbs := by
    rcases hi with (rfl | rfl | rfl)
    · rw [firstAbs]; omega
    · rw [lastAbs]; omega
    · rw [closeAbs]
  have separate {i j : ℕ} (hi : exceptional i) (hj : j ≤ 2 * M)
      (hr : ¬ exceptional j) : D i ≠ D j := by
    intro eq
    have abs := congrArg Int.natAbs eq
    rw [regularAbs hj hr] at abs
    have hjBound : edge j < 2 * M := by
      exact edgeBound (by
        have hn : j ≠ 2 * M := fun h => hr (Or.inr (Or.inr h))
        omega)
    rcases hi with (rfl | rfl | rfl)
    · rw [firstAbs] at abs
      have ij : edge j = q := by omega
      rw [first, regularAt hj hr ij (by omega), step q (by omega), if_neg (by omega)] at eq
      omega
    · rw [lastAbs] at abs
      have ij : edge j = q + 1 := by omega
      rw [last, regularAt hj hr ij (by omega), step (q + 1) (by omega), if_pos (by omega)] at eq
      omega
    · rw [closeAbs] at abs
      have ij : edge j = M := by omega
      rw [close, regularAt hj hr ij (by omega), step M (by omega), if_neg even] at eq
      omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact zBound _ (reverseBound i hi)
  · intro i hi j hj eq
    exact reverseInv.injective (zInject _ (reverseBound i hi) _ (reverseBound j hj) eq)
  · intro i hi j hj eq
    change D i = D j at eq
    by_cases iSpecial : exceptional i
    · by_cases jSpecial : exceptional j
      · have abs := congrArg Int.natAbs eq
        rcases iSpecial with (rfl | rfl | rfl) <;> rcases jSpecial with (rfl | rfl | rfl) <;>
          simp only [firstAbs, lastAbs, closeAbs] at abs <;> omega
      · exact (separate iSpecial hj jSpecial eq).elim
    · by_cases jSpecial : exceptional j
      · exact (separate jSpecial hi iSpecial eq.symm).elim
      · apply edgeInv.injective
        have abs := congrArg Int.natAbs eq
        rw [regularAbs hi iSpecial, regularAbs hj jSpecial] at abs
        have hi' : i < 2 * M := by
          have hn : i ≠ 2 * M := fun h => iSpecial (Or.inr (Or.inr h))
          omega
        have hj' : j < 2 * M := by
          have hn : j ≠ 2 * M := fun h => jSpecial (Or.inr (Or.inr h))
          omega
        have := edgeBound hi'
        have := edgeBound hj'
        omega
  · intro d hd hdm i hi j hj pos neg
    change D i = (d : ℤ) at pos
    change D j = -(d : ℤ) at neg
    have ai := congrArg Int.natAbs pos
    have aj := congrArg Int.natAbs neg
    rw [Int.natAbs_natCast] at ai
    rw [Int.natAbs_neg, Int.natAbs_natCast] at aj
    have iReg : ¬ exceptional i := fun h => (not_le_of_gt hdm) (ai ▸ exceptionalLarge h)
    have jReg : ¬ exceptional j := fun h => (not_le_of_gt hdm) (aj ▸ exceptionalLarge h)
    have hi' : i < 2 * M := by
      have hn : i ≠ 2 * M := fun h => iReg (Or.inr (Or.inr h))
      omega
    have hj' : j < 2 * M := by
      have hn : j ≠ 2 * M := fun h => jReg (Or.inr (Or.inr h))
      omega
    rw [regularAbs hi iReg] at ai
    rw [regularAbs hj jReg] at aj
    have := edgeBound hi'
    have := edgeBound hj'
    have same : i = j := edgeInv.injective (by omega)
    rw [same] at pos
    omega

theorem base (M : ℕ) (hM : 2 ≤ M) :
    ∃ f : Vert [2 * M + 1] → ℕ,
      (∀ v, f v < [2 * M + 1].sum) ∧ Function.Injective f ∧
      Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      ∀ d : ℕ, 0 < d → d < M → ∀ v w : Vert [2 * M + 1],
        (f (next v) : ℤ) - (f v : ℕ) = (d : ℤ) →
        (f (next w) : ℤ) - (f w : ℕ) ≠ -(d : ℤ) := by
  obtain ⟨labels, hBound, hInj, hDiff, hSign⟩ := naturalBase M hM
  obtain ⟨e, next_eq⟩ := singleton_vertices (2 * M + 1)
  let f : Vert [2 * M + 1] → ℕ := fun v => labels (e v).val
  let D : ℕ → ℤ := fun i => (labels (if i < 2 * M then i + 1 else 0) : ℤ) - (labels i : ℕ)
  have idx (v : Vert [2 * M + 1]) : (e v).val ≤ 2 * M := by
    have := (e v).isLt
    omega
  have diffs (v : Vert [2 * M + 1]) : (f (next v) : ℤ) - (f v : ℕ) = D (e v).val := by
    simp only [f, D, next_eq, finRotate_val]
    simp only [show ((e v).val + 1 < 2 * M + 1) ↔ (e v).val < 2 * M by omega]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro v
    simpa [f] using hBound (e v).val (idx v)
  · intro v w h
    exact e.injective (Fin.ext (hInj _ (idx v) _ (idx w) h))
  · intro v w h
    change (f (next v) : ℤ) - (f v : ℕ) = (f (next w) : ℤ) - (f w : ℕ) at h
    rw [diffs v, diffs w] at h
    exact e.injective (Fin.ext (hDiff _ (idx v) _ (idx w) h))
  · intro d hd hdm v w h
    rw [diffs v] at h
    rw [diffs w]
    exact hSign d hd hdm _ (idx v) _ (idx w) h

end DistinctOddGDL


namespace DistinctOddGDL

open OMA.S_arxiv_1908_11300

private theorem extend_of_block_negative {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m q : ℕ) (keep : ℕ → Prop) (a : ℕ → ℕ) (b : ℕ → ℤ)
    (aBelow : ∀ {j}, j < 2*m+1 → a j < ks.sum + 2*m + 1)
    (aOutside : ∀ {j}, j < 2*m+1 → a j ≤ m ∨ ks.sum + m < a j)
    (aInject : ∀ {i j}, i < 2*m+1 → j < 2*m+1 → a i = a j → i = j)
    (step : ∀ {j}, j < 2*m+1 →
      (a (if j+1 < 2*m+1 then j+1 else 0) : ℤ) - (a j : ℕ) = b j)
    (bBand : ∀ {j}, j < 2*m+1 →
      b j = -(q : ℤ) ∨ b j < -(ks.sum : ℤ) ∨ (ks.sum : ℤ) < b j)
    (bInject : ∀ {i j}, i < 2*m+1 → j < 2*m+1 → b i = b j → i = j)
    (bOpposite : ∀ d : ℕ, 0 < d → keep d →
      ∀ {i j}, i < 2*m+1 → j < 2*m+1 → b i = (d : ℤ) → b j ≠ -(d : ℤ))
    (missing : ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ -(q : ℤ)) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ d : ℕ, 0 < d → keep d → d ≠ q →
        (∀ v w : Vert ks, (f (next v) : ℤ) - (f v : ℕ) = (d : ℤ) →
          (f (next w) : ℤ) - (f w : ℕ) ≠ -(d : ℤ)) →
        ∀ v w : Vert ((2*m+1)::ks), (g (next v) : ℤ) - (g v : ℕ) = (d : ℤ) →
          (g (next w) : ℤ) - (g w : ℕ) ≠ -(d : ℤ) := by
  let n := ks.sum
  let front (j : Fin (2*m+1)) : Vert ((2*m+1)::ks) := ⟨⟨0, by simp⟩, j⟩
  let lift (v : Vert ks) : Vert ((2*m+1)::ks) := ⟨v.1.succ, v.2⟩
  have vertexCases (v : Vert ((2*m+1)::ks)) :
      (∃ j, v = front j) ∨ (∃ w, v = lift w) := by
    rcases v with ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero => exact Or.inl ⟨j, rfl⟩
    | succ i => exact Or.inr ⟨⟨⟨i, by simpa using hi⟩, j⟩, rfl⟩
  let g : Vert ((2*m+1)::ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => a j.val
    | i+1 => f ⟨⟨i, by simpa using hi⟩, j⟩ + (m+1)
  have gFront (j : Fin (2*m+1)) : g (front j) = a j.val := rfl
  have gLift (v : Vert ks) : g (lift v) = f v + (m+1) := by
    rcases v with ⟨⟨i, hi⟩, j⟩
    rfl
  have diffFront (j : Fin (2*m+1)) :
      (g (next (front j)) : ℤ) - (g (front j) : ℕ) = b j.val := by
    have eq : next (front j) = front (finRotate (2*m+1) j) := rfl
    rw [eq, gFront, gFront, finRotate_val]
    exact step j.isLt
  have diffLift (v : Vert ks) :
      (g (next (lift v)) : ℤ) - (g (lift v) : ℕ) =
        (f (next v) : ℤ) - (f v : ℕ) := by
    have eq : next (lift v) = lift (next v) := by rcases v with ⟨⟨i, hi⟩, j⟩; rfl
    rw [eq, gLift, gLift]
    omega
  have oldBand (v : Vert ks) :
      -(n : ℤ) < (f (next v) : ℤ) - (f v : ℕ) ∧ (f (next v) : ℤ) - (f v : ℕ) < (n : ℤ) := by
    have hv := bf v
    have hw := bf (next v)
    omega
  have diffDisjoint (i : Fin (2*m+1)) (v : Vert ks) :
      b i.val ≠ (f (next v) : ℤ) - (f v : ℕ) := by
    intro eq
    have hOld := oldBand v
    rcases bBand i.isLt with h | h | h
    · exact missing v (eq.symm.trans h)
    · omega
    · omega
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · rw [gFront, List.sum_cons]
      have h := aBelow i.isLt
      omega
    · rw [gLift, List.sum_cons]
      have h := bf u
      omega
  · intro v w eq
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases vertexCases w with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · rw [gFront, gFront] at eq
      exact congrArg front (Fin.ext (aInject i.isLt j.isLt eq))
    · rw [gFront, gLift] at eq
      have h := bf z
      rcases aOutside i.isLt with h' | h' <;> omega
    · rw [gLift, gFront] at eq
      have h := bf u
      rcases aOutside j.isLt with h' | h' <;> omega
    · rw [gLift, gLift] at eq
      exact congrArg lift (jf (by omega))
  · intro v w eq
    dsimp only at eq
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases vertexCases w with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · rw [diffFront, diffFront] at eq
      exact congrArg front (Fin.ext (bInject i.isLt j.isLt eq))
    · rw [diffFront, diffLift] at eq
      exact (diffDisjoint i z eq).elim
    · rw [diffLift, diffFront] at eq
      exact (diffDisjoint j u eq.symm).elim
    · rw [diffLift, diffLift] at eq
      exact congrArg lift (df eq)
  · intro d hd allowed different oldGuard v w hv hw
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases vertexCases w with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · rw [diffFront] at hv hw
      exact bOpposite d hd allowed i.isLt j.isLt hv hw
    · rw [diffFront] at hv
      rw [diffLift] at hw
      have hb := oldBand z
      rcases bBand i.isLt with h | h | h <;> omega
    · rw [diffLift] at hv
      rw [diffFront] at hw
      have hb := oldBand u
      rcases bBand j.isLt with h | h | h <;> omega
    · rw [diffLift] at hv hw
      exact oldGuard u z hv hw

private theorem reflected {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ))) :
    ∃ r : Vert ks → ℕ, (∀ v, r v < ks.sum) ∧ Function.Injective r ∧
      Function.Injective (fun v => (r (next v) : ℤ) - (r v : ℕ)) ∧
      ∀ v, (r (next v) : ℤ) - (r v : ℕ) = -((f (next v) : ℤ) - (f v : ℕ)) := by
  let r (v : Vert ks) := ks.sum - 1 - f v
  have flip (v : Vert ks) :
      (r (next v) : ℤ) - (r v : ℕ) = -((f (next v) : ℤ) - (f v : ℕ)) := by
    have h := bf v
    have h' := bf (next v)
    dsimp only [r]
    omega
  refine ⟨r, ?_, ?_, ?_, flip⟩
  · intro v
    have h := bf v
    dsimp only [r]
    omega
  · intro u v eq
    have h := bf u
    have h' := bf v
    apply jf
    dsimp only [r] at eq
    omega
  · intro u v eq
    apply df
    dsimp only at eq ⊢
    rw [flip u, flip v] at eq
    omega

private theorem extend_of_block {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m q : ℕ) (keep : ℕ → Prop) (a : ℕ → ℕ) (b : ℕ → ℤ)
    (aBelow : ∀ {j}, j < 2*m+1 → a j < ks.sum + 2*m + 1)
    (aOutside : ∀ {j}, j < 2*m+1 → a j ≤ m ∨ ks.sum + m < a j)
    (aInject : ∀ {i j}, i < 2*m+1 → j < 2*m+1 → a i = a j → i = j)
    (step : ∀ {j}, j < 2*m+1 →
      (a (if j+1 < 2*m+1 then j+1 else 0) : ℤ) - (a j : ℕ) = b j)
    (bBand : ∀ {j}, j < 2*m+1 →
      b j = -(q : ℤ) ∨ b j < -(ks.sum : ℤ) ∨ (ks.sum : ℤ) < b j)
    (bInject : ∀ {i j}, i < 2*m+1 → j < 2*m+1 → b i = b j → i = j)
    (bOpposite : ∀ d : ℕ, 0 < d → keep d →
      ∀ {i j}, i < 2*m+1 → j < 2*m+1 → b i = (d : ℤ) → b j ≠ -(d : ℤ))
    (available : ∀ v w : Vert ks, (f (next v) : ℤ) - (f v : ℕ) = (q : ℤ) →
      (f (next w) : ℤ) - (f w : ℕ) ≠ -(q : ℤ)) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ d : ℕ, 0 < d → keep d → d ≠ q →
        (∀ v w : Vert ks, (f (next v) : ℤ) - (f v : ℕ) = (d : ℤ) →
          (f (next w) : ℤ) - (f w : ℕ) ≠ -(d : ℤ)) →
        ∀ v w : Vert ((2*m+1)::ks), (g (next v) : ℤ) - (g v : ℕ) = (d : ℤ) →
          (g (next w) : ℤ) - (g w : ℕ) ≠ -(d : ℤ) := by
  by_cases missing : ∃ w, (f (next w) : ℤ) - (f w : ℕ) = -(q : ℤ)
  · obtain ⟨w, hw⟩ := missing
    have missingPositive (v : Vert ks) : (f (next v) : ℤ) - (f v : ℕ) ≠ (q : ℤ) :=
      fun hv => available v w hv hw
    obtain ⟨r, br, jr, dr, rFlip⟩ := reflected f bf jf df
    have rMissing (v : Vert ks) : (r (next v) : ℤ) - (r v : ℕ) ≠ -(q : ℤ) := by
      intro hv
      rw [rFlip] at hv
      exact missingPositive v (by omega)
    obtain ⟨s, bs, js, ds, keeps⟩ := extend_of_block_negative r br jr dr m q keep a b
      aBelow aOutside aInject step bBand bInject bOpposite rMissing
    obtain ⟨g, bg, jg, dg, gFlip⟩ := reflected s bs js ds
    refine ⟨g, bg, jg, dg, ?_⟩
    intro d hd allowed different guard v' w' hv' hw'
    have rGuard (v w : Vert ks) (hv : (r (next v) : ℤ) - (r v : ℕ) = (d : ℤ)) :
        (r (next w) : ℤ) - (r w : ℕ) ≠ -(d : ℤ) := by
      intro hw'
      rw [rFlip] at hv hw'
      exact guard w v (by omega) (by omega)
    rw [gFlip] at hv' hw'
    exact keeps d hd allowed different rGuard w' v' (by omega) (by omega)
  · exact extend_of_block_negative f bf jf df m q keep a b
      aBelow aOutside aInject step bBand bInject bOpposite (fun v hv => missing ⟨v, hv⟩)

/-- Insert an odd cycle using a free sign of its half-length. All other free signs
of the existing labeling are preserved. -/
theorem extend {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ ks.sum)
    (available : ∀ v w : Vert ks, (f (next v) : ℤ) - (f v : ℕ) = (m : ℤ) →
      (f (next w) : ℤ) - (f w : ℕ) ≠ -(m : ℤ)) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ d : ℕ, 0 < d → d ≠ m →
        (∀ v w : Vert ks, (f (next v) : ℤ) - (f v : ℕ) = (d : ℤ) →
          (f (next w) : ℤ) - (f w : ℕ) ≠ -(d : ℤ)) →
        ∀ v w : Vert ((2*m+1)::ks), (g (next v) : ℤ) - (g v : ℕ) = (d : ℤ) →
          (g (next w) : ℤ) - (g w : ℕ) ≠ -(d : ℤ) := by
  let n := ks.sum
  let a (j : ℕ) : ℕ := if j % 2 = 0 then j / 2 else n + 2*m - j / 2
  let b (j : ℕ) : ℤ := if j = 2*m then -(m : ℤ)
    else if j % 2 = 0 then (n : ℤ) + 2*(m : ℤ) - j else -((n : ℤ) + 2*(m : ℤ) - j)
  have aBelow {j : ℕ} (hj : j < 2*m+1) : a j < n + 2*m + 1 := by
    dsimp only [a]
    split_ifs <;> omega
  have aOutside {j : ℕ} (hj : j < 2*m+1) : a j ≤ m ∨ n + m < a j := by
    dsimp only [a]
    split_ifs <;> omega
  have aInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1)
      (eq : a i = a j) : i = j := by
    dsimp only [a] at eq
    by_cases pi : i % 2 = 0 <;> by_cases pj : j % 2 = 0 <;> simp only [pi, pj, if_true, if_false] at eq <;> omega
  have step {j : ℕ} (hj : j < 2*m+1) :
      (a (if j+1 < 2*m+1 then j+1 else 0) : ℤ) - (a j : ℕ) = b j := by
    by_cases last : j = 2*m
    · have wrap : ¬ j + 1 < 2*m+1 := by omega
      have even : j % 2 = 0 := by omega
      simp only [a, b, if_neg wrap, if_pos last, if_pos even, Nat.zero_mod, Nat.zero_div, if_true,
        Int.natCast_zero]
      omega
    · have advance : j+1 < 2*m+1 := by omega
      by_cases even : j % 2 = 0
      · have odd : (j+1) % 2 ≠ 0 := by omega
        simp only [a, b, if_pos advance, if_neg last, if_pos even, if_neg odd]
        omega
      · have evenNext : (j+1) % 2 = 0 := by omega
        simp only [a, b, if_pos advance, if_neg last, if_neg even, if_pos evenNext]
        omega
  have bBand {j : ℕ} (hj : j < 2*m+1) :
      b j = -(m : ℤ) ∨ b j < -(n : ℤ) ∨ (n : ℤ) < b j := by
    dsimp only [b]
    split_ifs <;> omega
  have bAbs {j : ℕ} (hj : j < 2*m+1) :
      (b j).natAbs = if j = 2*m then m else n + 2*m - j := by
    by_cases last : j = 2*m
    · simp [b, last]
    · have nonneg : 0 ≤ (n : ℤ) + 2*(m : ℤ) - j := by omega
      have absEq : ((n : ℤ) + 2*(m : ℤ) - j).natAbs = n + 2*m - j := by omega
      by_cases even : j % 2 = 0
      · simp only [b, if_neg last, if_pos even, absEq]
      · simp only [b, if_neg last, if_neg even, Int.natAbs_neg, absEq]
  have bAbsInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1)
      (eq : (b i).natAbs = (b j).natAbs) : i = j := by
    rw [bAbs hi, bAbs hj] at eq
    by_cases li : i = 2*m <;> by_cases lj : j = 2*m <;>
      simp only [li, lj, if_true, if_false] at eq <;> omega
  have bInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1)
      (eq : b i = b j) : i = j := bAbsInject hi hj (congrArg Int.natAbs eq)
  have bOpposite (d : ℕ) (hd : 0 < d) (_ : True) {i j : ℕ}
      (hi : i < 2*m+1) (hj : j < 2*m+1) (ei : b i = (d : ℤ)) : b j ≠ -(d : ℤ) := by
    intro ej
    have absEq : (b i).natAbs = (b j).natAbs := by rw [ei, ej, Int.natAbs_neg]
    have same := bAbsInject hi hj absEq
    rw [same] at ei
    omega
  obtain ⟨g, bg, jg, dg, preserves⟩ :=
    extend_of_block f bf jf df m m (fun _ => True) a b
      aBelow aOutside aInject step bBand bInject bOpposite available
  exact ⟨g, bg, jg, dg, fun d hd different => preserves d hd trivial different⟩

set_option maxHeartbeats 1200000 in
/-- Use the opposite order on the last two lower and upper labels. The closing
edge now has magnitude one less than the half-length of the added cycle. -/
theorem extend_smaller {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m : ℕ) (hm : 2 ≤ m) (hmn : m-1 ≤ ks.sum)
    (available : ∀ v w : Vert ks, (f (next v) : ℤ) - (f v : ℕ) = ((m-1 : ℕ) : ℤ) →
      (f (next w) : ℤ) - (f w : ℕ) ≠ -((m-1 : ℕ) : ℤ)) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ d : ℕ, 0 < d → d ≤ ks.sum → d ≠ m-1 →
        (∀ v w : Vert ks, (f (next v) : ℤ) - (f v : ℕ) = (d : ℤ) →
          (f (next w) : ℤ) - (f w : ℕ) ≠ -(d : ℤ)) →
        ∀ v w : Vert ((2*m+1)::ks), (g (next v) : ℤ) - (g v : ℕ) = (d : ℤ) →
          (g (next w) : ℤ) - (g w : ℕ) ≠ -(d : ℤ) := by
  let n := ks.sum
  let z (j : ℕ) : ℕ := if j % 2 = 0 then j / 2 else n + 2*m - j / 2
  let perm (j : ℕ) : ℕ :=
    if j+3 = 2*m ∨ j+2 = 2*m then j+2
    else if j+1 = 2*m ∨ j = 2*m then j-2 else j
  let a (j : ℕ) : ℕ := z (perm j)
  let b (j : ℕ) : ℤ :=
    if j+4 < 2*m then
      if j % 2 = 0 then (n : ℤ) + 2*(m : ℤ) - j else -((n : ℤ) + 2*(m : ℤ) - j)
    else if j+4 = 2*m then (n : ℤ)+3
    else if j+3 = 2*m then -((n : ℤ)+1)
    else if j+2 = 2*m then (n : ℤ)+2
    else if j+1 = 2*m then -((n : ℤ)+3)
    else -((m-1 : ℕ) : ℤ)
  have permBelow {j : ℕ} (hj : j < 2*m+1) : perm j < 2*m+1 := by
    dsimp only [perm]
    split_ifs <;> omega
  have permTwice {j : ℕ} (hj : j < 2*m+1) : perm (perm j) = j := by
    dsimp only [perm]
    split_ifs <;> omega
  have zBelow {j : ℕ} (hj : j < 2*m+1) : z j < n+2*m+1 := by
    dsimp only [z]
    split_ifs <;> omega
  have zOutside {j : ℕ} (hj : j < 2*m+1) : z j ≤ m ∨ n+m < z j := by
    dsimp only [z]
    split_ifs <;> omega
  have zInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1) (eq : z i = z j) : i = j := by
    dsimp only [z] at eq
    by_cases pi : i % 2 = 0 <;> by_cases pj : j % 2 = 0 <;>
      simp only [pi, pj, if_true, if_false] at eq <;> omega
  have aBelow {j : ℕ} (hj : j < 2*m+1) : a j < n+2*m+1 := zBelow (permBelow hj)
  have aOutside {j : ℕ} (hj : j < 2*m+1) : a j ≤ m ∨ n+m < a j := zOutside (permBelow hj)
  have aInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1) (eq : a i = a j) : i = j := by
    have same : perm i = perm j := zInject (permBelow hi) (permBelow hj) eq
    exact (permTwice hi).symm.trans ((congrArg perm same).trans (permTwice hj))
  have before {j : ℕ} (h : j+4 ≤ 2*m) : a j = z j := by
    dsimp only [a, perm]
    split_ifs <;> (try rfl) <;> omega
  have lastLabels {j : ℕ} (hj : j < 2*m+1) (late : 2*m ≤ j+4) :
      a j = if j+4 = 2*m then m-2
        else if j+3 = 2*m then n+m+1
        else if j+2 = 2*m then m
        else if j+1 = 2*m then n+m+2 else m-1 := by
    dsimp only [a, z, perm]
    split_ifs <;> omega
  have aZero : a 0 = 0 := by
    rw [before (by omega : 0+4 ≤ 2*m)]
    simp [z]
  have step {j : ℕ} (hj : j < 2*m+1) :
      (a (if j+1 < 2*m+1 then j+1 else 0) : ℤ) - (a j : ℕ) = b j := by
    by_cases early : j+4 < 2*m
    · have advance : j+1 < 2*m+1 := by omega
      rw [if_pos advance, before (by omega : j+1+4 ≤ 2*m), before early.le]
      dsimp only [b, z]
      rw [if_pos early]
      by_cases even : j % 2 = 0
      · have odd : (j+1) % 2 ≠ 0 := by omega
        simp only [if_pos even, if_neg odd]
        omega
      · have evenNext : (j+1) % 2 = 0 := by omega
        simp only [if_neg even, if_pos evenNext]
        omega
    · rw [lastLabels hj (by omega)]
      by_cases last : j = 2*m
      · rw [if_neg (by omega : ¬ j+1 < 2*m+1), aZero]
        dsimp only [b]
        split_ifs <;> omega
      · have advance : j+1 < 2*m+1 := by omega
        rw [if_pos advance, lastLabels advance (by omega)]
        dsimp only [b]
        split_ifs <;> omega
  have bBand {j : ℕ} (hj : j < 2*m+1) :
      b j = -((m-1 : ℕ) : ℤ) ∨ b j < -(n : ℤ) ∨ (n : ℤ) < b j := by
    dsimp only [b]
    split_ifs <;> omega
  have bInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1) (eq : b i = b j) : i = j := by
    dsimp only [b] at eq
    split_ifs at eq <;> omega
  have bOpposite (d : ℕ) (hd : 0 < d) (hBound : d ≤ n) {i j : ℕ}
      (hi : i < 2*m+1) (_ : j < 2*m+1) (ei : b i = (d : ℤ)) : b j ≠ -(d : ℤ) := by
    rcases bBand hi with h | h | h <;> omega
  exact extend_of_block f bf jf df m (m-1) (fun d => d ≤ ks.sum) a b
    aBelow aOutside aInject step bBand bInject bOpposite available

end DistinctOddGDL


namespace DistinctOddGDL

open OMA.S_arxiv_1908_11300

/-- Each pair stores a half-length and the chosen unsigned closing difference.
The closing differences are distinct and smaller than the terminal half-length. -/
theorem layered_labels (M : ℕ) (hM : 2 ≤ M) :
    ∀ entries : List (ℕ × ℕ), (entries.map Prod.snd).Nodup →
      (∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
        (p.2 = p.1 ∨ p.2 + 1 = p.1)) →
      let ks := (entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]
      ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
        Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
        ∀ d : ℕ, 0 < d → d < M → d ∉ entries.map Prod.snd →
          ∀ v w : Vert ks, (f (next v) : ℤ) - (f v : ℕ) = (d : ℤ) →
            (f (next w) : ℤ) - (f w : ℕ) ≠ -(d : ℤ) := by
  intro entries
  induction entries with
  | nil =>
    intro _ _
    obtain ⟨f, bf, jf, df, reserve⟩ := base M hM
    exact ⟨f, bf, jf, df, fun d positive small _ => reserve d positive small⟩
  | cons p entries ih =>
    intro distinct options
    obtain ⟨fresh, tailDistinct⟩ :=
      List.nodup_cons.mp (show (p.2 :: entries.map Prod.snd).Nodup from distinct)
    obtain ⟨positive, small, size, closure⟩ := options p List.mem_cons_self
    obtain ⟨f, bf, jf, df, reserve⟩ :=
      ih tailDistinct (fun q hq => options q (List.mem_cons_of_mem p hq))
    let old := (entries.map fun q => 2 * q.1 + 1) ++ [2 * M + 1]
    let new := (2 * p.1 + 1) :: old
    have enough : M ≤ old.sum := by
      simp only [old, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    have available := reserve p.2 positive small fresh
    have added : ∃ g : Vert new → ℕ, (∀ v, g v < new.sum) ∧ Function.Injective g ∧
        Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
        ∀ d : ℕ, 0 < d → d < M → d ≠ p.2 → d ∉ entries.map Prod.snd →
          ∀ v w : Vert new, (g (next v) : ℤ) - (g v : ℕ) = (d : ℤ) →
            (g (next w) : ℤ) - (g w : ℕ) ≠ -(d : ℤ) := by
      rcases closure with unchanged | smaller
      · have availableSame := available
        rw [unchanged] at availableSame
        obtain ⟨g, bg, jg, dg, preserve⟩ :=
          extend (ks := old) f bf jf df p.1 (by omega) (size.trans enough) availableSame
        refine ⟨g, bg, jg, dg, ?_⟩
        intro d hd hdM notHead notTail
        exact preserve d hd (by omega) (reserve d hd hdM notTail)
      · have half : p.1 - 1 = p.2 := by omega
        have availableLower := available
        rw [← half] at availableLower
        obtain ⟨g, bg, jg, dg, preserve⟩ :=
          extend_smaller (ks := old) f bf jf df p.1 (by omega)
            (by omega) availableLower
        refine ⟨g, bg, jg, dg, ?_⟩
        intro d hd hdM notHead notTail
        exact preserve d hd (by omega) (by omega) (reserve d hd hdM notTail)
    obtain ⟨g, bg, jg, dg, preserve⟩ := added
    refine ⟨g, bg, jg, dg, ?_⟩
    intro d hd hdM missing
    have notHead : d ≠ p.2 := fun eq => missing (by simp [eq])
    have notTail : d ∉ entries.map Prod.snd :=
      fun hit => missing (List.mem_cons_of_mem p.2 hit)
    exact preserve d hd hdM notHead notTail

theorem layers_has_gdl (ks : List ℕ) (M : ℕ) (entries : List (ℕ × ℕ))
    (hM : 2 ≤ M)
    (order : ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]))
    (distinct : (entries.map Prod.snd).Nodup)
    (options : ∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
      (p.2 = p.1 ∨ p.2 + 1 = p.1)) : HasGDL ks := by
  obtain ⟨f, bf, jf, df, _⟩ := layered_labels M hM entries distinct options
  exact hasGDL_perm order.symm (hasGDL_of_nat f bf jf df)

end DistinctOddGDL


namespace OMA.R_arxiv_1908_11300_R1_H1_R4

open OMA.S_arxiv_1908_11300

/-!
A closing difference can also be one less than its circuit's half-length.
Assigning different magnitudes to the outer circuits now permits repeated
lengths. A terminal circuit reserves at least one sign for every smaller
magnitude. This extends the distinct-length nesting in PR #150539.
-/

/-- The remaining lists with two or more triangles. -/
def H1 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    2 ≤ ks.count 3 →
    (¬ ∃ (M : ℕ) (entries : List (ℕ × ℕ)),
      2 ≤ M ∧ ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]) ∧
        (entries.map Prod.snd).Nodup ∧
        ∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
          (p.2 = p.1 ∨ p.2 + 1 = p.1)) →
    HasGDL ks

/-- The remaining lists with at most one triangle. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    ks.count 3 ≤ 1 →
    (¬ ∃ (M : ℕ) (entries : List (ℕ × ℕ)),
      2 ≤ M ∧ ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]) ∧
        (entries.map Prod.snd).Nodup ∧
        ∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
          (p.2 = p.1 ∨ p.2 + 1 = p.1)) →
    HasGDL ks

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1.H1 := by
  classical
  intro manyTriangles fewTriangles ks hlen hodd
  by_cases layout : ∃ (M : ℕ) (entries : List (ℕ × ℕ)),
      2 ≤ M ∧ ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]) ∧
        (entries.map Prod.snd).Nodup ∧
        ∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
          (p.2 = p.1 ∨ p.2 + 1 = p.1)
  · obtain ⟨M, entries, hM, arranged, distinct, options⟩ := layout
    exact DistinctOddGDL.layers_has_gdl ks M entries hM arranged distinct options
  · by_cases triangles : 2 ≤ ks.count 3
    · exact manyTriangles ks hlen hodd triangles layout
    · exact fewTriangles ks hlen hodd (by omega) layout

end OMA.R_arxiv_1908_11300_R1_H1_R4

