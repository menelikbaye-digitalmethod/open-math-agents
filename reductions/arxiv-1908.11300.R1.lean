import OMAStatements.S_arxiv_1908_11300

-- Reduction of arxiv-1908.11300 ("On graceful difference labelings of disjoint unions of circuits")
-- Proves unconditionally:
--   1. Both forbidden cases: ¬ HasGDL [3] and ¬ HasGDL [2, 3]
--   2. Permutation invariance of HasGDL
--   3. All single circuits C_n (n ≥ 2, n ≠ 3)
--   4. Stripping all even circuits C_{2k} (k ≥ 1, k ≠ 2) and pairs 2 C_4
--   5. Base cases [2, 2, 3], [4, 4, 3], [2k, 3] (k ≥ 2), [4, 2k+1] (k ≥ 1)
--   6. All pairs of two odd circuits [2a+1, 2b+1] (a, b ≥ 1) via Ping-Pong Pumping + Master Extension
-- Reducing the full conjecture to H1 (≥ 3 odd circuits) and H2 (C_4 + ≥ 2 odd circuits).

namespace OMA.R_arxiv_1908_11300_R1

open OMA.S_arxiv_1908_11300

def H1 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    OMA.S_arxiv_1908_11300.HasGDL ks

def H2 : Prop :=
  ∀ ks : List ℕ, 2 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    OMA.S_arxiv_1908_11300.HasGDL (4 :: ks)

section

/-! ### 1. Basic API: cardinality, Nat-valued labelings, and permutation invariance -/

private lemma card_vert (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

private lemma hasGDL_of_nat {ks : List ℕ} (f : Vert ks → ℕ)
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

private lemma nat_of_hasGDL {ks : List ℕ} (h : HasGDL ks) :
    ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
      Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ) := by
  rcases h with ⟨e, he⟩
  refine ⟨fun v => (e v : ℕ), ?_, ?_, ?_⟩
  · intro v; rw [← card_vert]; exact (e v).isLt
  · intro u v huv; exact e.injective (Fin.ext huv)
  · exact he

private lemma finRotate_val {n : ℕ} (j : Fin n) :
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

private lemma finRotate_cast {m n : ℕ} (h : m = n) (j : Fin m) :
    (finRotate m j).cast h = finRotate n (j.cast h) := by
  subst h; rfl

private lemma perm_equiv {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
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

private lemma hasGDL_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) (h : HasGDL ks₁) :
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

private lemma hasGDL_nil : HasGDL [] :=
  hasGDL_of_nat (fun v => Fin.elim0 v.1) (fun v => Fin.elim0 v.1)
    (fun u => Fin.elim0 u.1) (fun u => Fin.elim0 u.1)

/-! ### 2. Forbidden cases: [3] and [2, 3] -/

private lemma not_hasGDL_three : ¬ HasGDL [3] := by
  intro h
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  let v0 : Vert [3] := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let v1 : Vert [3] := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let v2 : Vert [3] := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
  have hn0 : next v0 = v1 := by decide
  have hn1 : next v1 = v2 := by decide
  have hn2 : next v2 = v0 := by decide
  have hb0 : f v0 < 3 := hbound v0
  have hb1 : f v1 < 3 := hbound v1
  have hb2 : f v2 < 3 := hbound v2
  have h01 : f v0 ≠ f v1 := fun hEq => absurd (hinj hEq) (by decide)
  have h02 : f v0 ≠ f v2 := fun hEq => absurd (hinj hEq) (by decide)
  have h12 : f v1 ≠ f v2 := fun hEq => absurd (hinj hEq) (by decide)
  have hd01 : (f v1 : ℤ) - f v0 ≠ (f v2 : ℤ) - f v1 := fun hEq => by
    have := hdiff (show (f (next v0) : ℤ) - f v0 = (f (next v1) : ℤ) - f v1 by simpa [hn0, hn1] using hEq)
    exact absurd this (by decide)
  have hd02 : (f v1 : ℤ) - f v0 ≠ (f v0 : ℤ) - f v2 := fun hEq => by
    have := hdiff (show (f (next v0) : ℤ) - f v0 = (f (next v2) : ℤ) - f v2 by simpa [hn0, hn2] using hEq)
    exact absurd this (by decide)
  have hd12 : (f v2 : ℤ) - f v1 ≠ (f v0 : ℤ) - f v2 := fun hEq => by
    have := hdiff (show (f (next v1) : ℤ) - f v1 = (f (next v2) : ℤ) - f v2 by simpa [hn1, hn2] using hEq)
    exact absurd this (by decide)
  omega

private lemma no_gdl_23_sorted (a b c d e : ℕ)
    (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5) (he : e < 5)
    (hab : a < b) (hcd : c < d) (hce : c < e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (h12 : (b : ℤ) - a ≠ (a : ℤ) - b)
    (h13 : (b : ℤ) - a ≠ (d : ℤ) - c)
    (h14 : (b : ℤ) - a ≠ (e : ℤ) - d)
    (h15 : (b : ℤ) - a ≠ (c : ℤ) - e)
    (h23 : (a : ℤ) - b ≠ (d : ℤ) - c)
    (h24 : (a : ℤ) - b ≠ (e : ℤ) - d)
    (h25 : (a : ℤ) - b ≠ (c : ℤ) - e)
    (h34 : (d : ℤ) - c ≠ (e : ℤ) - d)
    (h35 : (d : ℤ) - c ≠ (c : ℤ) - e)
    (h45 : (e : ℤ) - d ≠ (c : ℤ) - e) : False := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    interval_cases d <;> interval_cases e <;> omega

private lemma no_gdl_23_wlog_ab (a b c d e : ℕ)
    (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5) (he : e < 5)
    (hab : a < b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h12 : (b : ℤ) - a ≠ (a : ℤ) - b)
    (h13 : (b : ℤ) - a ≠ (d : ℤ) - c)
    (h14 : (b : ℤ) - a ≠ (e : ℤ) - d)
    (h15 : (b : ℤ) - a ≠ (c : ℤ) - e)
    (h23 : (a : ℤ) - b ≠ (d : ℤ) - c)
    (h24 : (a : ℤ) - b ≠ (e : ℤ) - d)
    (h25 : (a : ℤ) - b ≠ (c : ℤ) - e)
    (h34 : (d : ℤ) - c ≠ (e : ℤ) - d)
    (h35 : (d : ℤ) - c ≠ (c : ℤ) - e)
    (h45 : (e : ℤ) - d ≠ (c : ℤ) - e) : False := by
  by_cases hc_min : c < d ∧ c < e
  · exact no_gdl_23_sorted a b c d e ha hb hc hd he hab hc_min.1 hc_min.2
      hac had hae hbc hbd hbe hde h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  · by_cases hd_min : d < e ∧ d < c
    · exact no_gdl_23_sorted a b d e c ha hb hd he hc hab hd_min.1 hd_min.2
        had hae hac hbd hbe hbc hce.symm h12 h14 h15 h13 h24 h25 h23 h45 h34.symm h35.symm
    · have he_min : e < c ∧ e < d := by omega
      exact no_gdl_23_sorted a b e c d ha hb he hc hd hab he_min.1 he_min.2
        hae hac had hbe hbc hbd hcd h12 h15 h13 h14 h25 h23 h24 h35.symm h45.symm h34

private lemma not_hasGDL_two_three : ¬ HasGDL [2, 3] := by
  intro h
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  let v0 : Vert [2, 3] := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let v1 : Vert [2, 3] := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let v2 : Vert [2, 3] := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  let v3 : Vert [2, 3] := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
  let v4 : Vert [2, 3] := ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩
  have hn0 : next v0 = v1 := by decide
  have hn1 : next v1 = v0 := by decide
  have hn2 : next v2 = v3 := by decide
  have hn3 : next v3 = v4 := by decide
  have hn4 : next v4 = v2 := by decide
  have hne : ∀ {u v : Vert [2, 3]}, u ≠ v → f u ≠ f v := fun huv hEq => huv (hinj hEq)
  have hdne : ∀ {u v : Vert [2, 3]}, u ≠ v → (f (next u) : ℤ) - f u ≠ (f (next v) : ℤ) - f v :=
    fun huv hEq => huv (hdiff hEq)
  have hab : f v0 ≠ f v1 := hne (by decide)
  have h12 : (f v1 : ℤ) - f v0 ≠ (f v0 : ℤ) - f v1 := by simpa [hn0, hn1] using hdne (show v0 ≠ v1 by decide)
  have h13 : (f v1 : ℤ) - f v0 ≠ (f v3 : ℤ) - f v2 := by simpa [hn0, hn2] using hdne (show v0 ≠ v2 by decide)
  have h14 : (f v1 : ℤ) - f v0 ≠ (f v4 : ℤ) - f v3 := by simpa [hn0, hn3] using hdne (show v0 ≠ v3 by decide)
  have h15 : (f v1 : ℤ) - f v0 ≠ (f v2 : ℤ) - f v4 := by simpa [hn0, hn4] using hdne (show v0 ≠ v4 by decide)
  have h23 : (f v0 : ℤ) - f v1 ≠ (f v3 : ℤ) - f v2 := by simpa [hn1, hn2] using hdne (show v1 ≠ v2 by decide)
  have h24 : (f v0 : ℤ) - f v1 ≠ (f v4 : ℤ) - f v3 := by simpa [hn1, hn3] using hdne (show v1 ≠ v3 by decide)
  have h25 : (f v0 : ℤ) - f v1 ≠ (f v2 : ℤ) - f v4 := by simpa [hn1, hn4] using hdne (show v1 ≠ v4 by decide)
  have h34 : (f v3 : ℤ) - f v2 ≠ (f v4 : ℤ) - f v3 := by simpa [hn2, hn3] using hdne (show v2 ≠ v3 by decide)
  have h35 : (f v3 : ℤ) - f v2 ≠ (f v2 : ℤ) - f v4 := by simpa [hn2, hn4] using hdne (show v2 ≠ v4 by decide)
  have h45 : (f v4 : ℤ) - f v3 ≠ (f v2 : ℤ) - f v4 := by simpa [hn3, hn4] using hdne (show v3 ≠ v4 by decide)
  by_cases hlt : f v0 < f v1
  · exact no_gdl_23_wlog_ab (f v0) (f v1) (f v2) (f v3) (f v4)
      (hbound v0) (hbound v1) (hbound v2) (hbound v3) (hbound v4)
      hlt (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  · exact no_gdl_23_wlog_ab (f v1) (f v0) (f v2) (f v3) (f v4)
      (hbound v1) (hbound v0) (hbound v2) (hbound v3) (hbound v4)
      (by omega) (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      h12.symm h23 h24 h25 h13 h14 h15 h34 h35 h45

/-! ### 3. Even-circuit insertion lemmas (Hertz-Picouleau Lemmas 2, 3, 4) -/

private lemma hasGDL_cons_two {ks : List ℕ} (h : HasGDL ks) : HasGDL (2 :: ks) := by
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  let m := ks.sum
  let g : Vert (2 :: ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => if j.1 = 0 then 0 else m + 1
    | i' + 1 => f ⟨⟨i', by simpa using hi⟩, j⟩ + 1
  have hg_bound : ∀ v, g v < (2 :: ks).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change (if j.1 = 0 then 0 else m + 1) < 2 + m
      split_ifs <;> omega
    | succ i' =>
      have := hbound ⟨⟨i', by simpa using hi⟩, j⟩
      change f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 < 2 + m
      omega
  have hg_inj : Function.Injective g := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change (if j₁.1 = 0 then 0 else m + 1) = (if j₂.1 = 0 then 0 else m + 1) at hEq
        have hj1 : j₁.1 < 2 := j₁.2
        have hj2 : j₂.1 < 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        change (if j₁.1 = 0 then 0 else m + 1) = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
        split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = (if j₂.1 = 0 then 0 else m + 1) at hEq
        have := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
        split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hg_diff0 : ∀ j : Fin 2,
      (g (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - g ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then (m + 1 : ℤ) else -(m + 1 : ℤ) := by
    intro ⟨j, hj⟩
    change ((if (finRotate 2 ⟨j, hj⟩).1 = 0 then 0 else m + 1 : ℕ) : ℤ) -
      ((if j = 0 then 0 else m + 1 : ℕ) : ℤ) = _
    rw [finRotate_val]
    interval_cases j <;> simp
  have hg_diffS : ∀ (i' : ℕ) (hi : i' + 1 < (2 :: ks).length) (j : Fin (ks[i']'(by simpa using hi))),
      (g (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - g ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i', by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine hasGDL_of_nat g hg_bound hg_inj ?_
  intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero =>
    cases i₂ with
    | zero =>
      rw [hg_diff0 j₁, hg_diff0 j₂] at hEq
      have hj1 : j₁.1 < 2 := j₁.2
      have hj2 : j₂.1 < 2 := j₂.2
      have hj : j₁ = j₂ := Fin.ext (by split_ifs at hEq <;> omega)
      subst hj; rfl
    | succ i₂' =>
      rw [hg_diff0 j₁, hg_diffS i₂' hi₂ j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩)
      have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
      split_ifs at hEq <;> omega
  | succ i₁' =>
    cases i₂ with
    | zero =>
      rw [hg_diffS i₁' hi₁ j₁, hg_diff0 j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩)
      have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
      split_ifs at hEq <;> omega
    | succ i₂' =>
      rw [hg_diffS i₁' hi₁ j₁, hg_diffS i₂' hi₂ j₂] at hEq
      have hv := hdiff hEq
      have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
      subst h1
      have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
      subst h2; rfl

private lemma hasGDL_cons_two_mul {ks : List ℕ} (k : ℕ) (hk : 3 ≤ k) (h : HasGDL ks) :
    HasGDL (2 * k :: ks) := by
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  let m := ks.sum
  let b : ℕ := if (k / 2) % 2 = 1 then k / 2 else k / 2 - 1
  let r : ℕ → ℕ := fun i =>
    if k % 2 = 1 then k - 1 - i
    else if i < b then k - 1 - i
    else if i = b then 0
    else k - i
  have hr_lt : ∀ i < k, r i < k := by
    intro i hi
    dsimp only [r, b]
    split_ifs <;> omega
  have hr_inj : ∀ i₁ < k, ∀ i₂ < k, r i₁ = r i₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ hEq
    dsimp only [r, b] at hEq
    split_ifs at hEq <;> omega
  have hup_inj : ∀ i₁ < k, ∀ i₂ < k, (r i₁ : ℤ) - i₁ = (r i₂ : ℤ) - i₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ hEq
    dsimp only [r, b] at hEq
    split_ifs at hEq <;> omega
  have hdn_inj : ∀ i₁ < k, ∀ i₂ < k,
      (r i₁ : ℤ) - ((if i₁ + 1 < k then i₁ + 1 else 0 : ℕ) : ℤ) =
      (r i₂ : ℤ) - ((if i₂ + 1 < k then i₂ + 1 else 0 : ℕ) : ℤ) → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ hEq
    dsimp only [r, b] at hEq
    split_ifs at hEq <;> omega
  let g : Vert (2 * k :: ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => if j.1 % 2 = 0 then j.1 / 2 else m + k + r (j.1 / 2)
    | i' + 1 => f ⟨⟨i', by simpa using hi⟩, j⟩ + k
  have hg_bound : ∀ v, g v < (2 * k :: ks).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change (if j.1 % 2 = 0 then j.1 / 2 else m + k + r (j.1 / 2)) < 2 * k + m
      have hj : j.1 < 2 * k := j.2
      have hrl := hr_lt (j.1 / 2) (by omega)
      split_ifs <;> omega
    | succ i' =>
      have := hbound ⟨⟨i', by simpa using hi⟩, j⟩
      change f ⟨⟨i', by simpa using hi⟩, j⟩ + k < 2 * k + m
      omega
  have hg_inj : Function.Injective g := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change (if j₁.1 % 2 = 0 then j₁.1 / 2 else m + k + r (j₁.1 / 2)) =
          (if j₂.1 % 2 = 0 then j₂.1 / 2 else m + k + r (j₂.1 / 2)) at hEq
        have hj1 : j₁.1 < 2 * k := j₁.2
        have hj2 : j₂.1 < 2 * k := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          split_ifs at hEq with h1 h2 h2
          · omega
          · omega
          · omega
          · have := hr_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
            omega)
        subst hj; rfl
      | succ i₂' =>
        change (if j₁.1 % 2 = 0 then j₁.1 / 2 else m + k + r (j₁.1 / 2)) =
          f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + k at hEq
        have hj1 : j₁.1 < 2 * k := j₁.2
        have hb := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
        split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + k =
          (if j₂.1 % 2 = 0 then j₂.1 / 2 else m + k + r (j₂.1 / 2)) at hEq
        have hj2 : j₂.1 < 2 * k := j₂.2
        have hb := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
        split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + k = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + k at hEq
        have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hg_diff0 : ∀ j : Fin (2 * k),
      (g (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - g ⟨⟨0, by simp⟩, j⟩ =
        if j.1 % 2 = 0 then (m + k : ℤ) + (r (j.1 / 2) : ℤ) - (j.1 / 2 : ℕ)
        else -((m + k : ℤ) + (r (j.1 / 2) : ℤ) -
          ((if j.1 / 2 + 1 < k then j.1 / 2 + 1 else 0 : ℕ) : ℤ)) := by
    intro j
    have hj : j.1 < 2 * k := j.2
    change ((if (finRotate (2 * k) j).1 % 2 = 0 then (finRotate (2 * k) j).1 / 2
        else m + k + r ((finRotate (2 * k) j).1 / 2) : ℕ) : ℤ) -
      ((if j.1 % 2 = 0 then j.1 / 2 else m + k + r (j.1 / 2) : ℕ) : ℤ) = _
    rw [finRotate_val]
    by_cases hev : j.1 % 2 = 0
    · have hlt : j.1 + 1 < 2 * k := by omega
      have hmod : (j.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (j.1 + 1) / 2 = j.1 / 2 := by omega
      rw [if_pos hlt, if_neg hmod, if_pos hev, if_pos hev, hdiv]
      omega
    · by_cases hlt : j.1 + 1 < 2 * k
      · have hmod : (j.1 + 1) % 2 = 0 := by omega
        have hdiv : (j.1 + 1) / 2 = j.1 / 2 + 1 := by omega
        have hdiv_lt : j.1 / 2 + 1 < k := by omega
        rw [if_pos hlt, if_pos hmod, if_neg hev, if_neg hev, if_pos hdiv_lt, hdiv]
        omega
      · have hdiv_nlt : ¬ (j.1 / 2 + 1 < k) := by omega
        rw [if_neg hlt, if_pos (by decide : 0 % 2 = 0), if_neg hev, if_neg hev, if_neg hdiv_nlt]
        simp only [Nat.zero_div, Nat.cast_zero]
        omega
  have hg_diffS : ∀ (i' : ℕ) (hi : i' + 1 < (2 * k :: ks).length) (j : Fin (ks[i']'(by simpa using hi))),
      (g (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - g ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i', by simpa using hi⟩, j⟩) + k : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, j⟩ + k : ℕ) : ℤ) = _
    omega
  refine hasGDL_of_nat g hg_bound hg_inj ?_
  intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero =>
    cases i₂ with
    | zero =>
      rw [hg_diff0 j₁, hg_diff0 j₂] at hEq
      have hj1 : j₁.1 < 2 * k := j₁.2
      have hj2 : j₂.1 < 2 * k := j₂.2
      have hr1 := hr_lt (j₁.1 / 2) (by omega)
      have hr2 := hr_lt (j₂.1 / 2) (by omega)
      have hj : j₁ = j₂ := Fin.ext (by
        by_cases h1 : j₁.1 % 2 = 0 <;> by_cases h2 : j₂.1 % 2 = 0
        · rw [if_pos h1, if_pos h2] at hEq
          have := hup_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
          omega
        · rw [if_pos h1, if_neg h2] at hEq
          split_ifs at hEq <;> omega
        · rw [if_neg h1, if_pos h2] at hEq
          split_ifs at hEq <;> omega
        · rw [if_neg h1, if_neg h2] at hEq
          have := hdn_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
          omega)
      subst hj; rfl
    | succ i₂' =>
      rw [hg_diff0 j₁, hg_diffS i₂' hi₂ j₂] at hEq
      have hj1 : j₁.1 < 2 * k := j₁.2
      have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩)
      have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
      have hr1 := hr_lt (j₁.1 / 2) (by omega)
      split_ifs at hEq <;> omega
  | succ i₁' =>
    cases i₂ with
    | zero =>
      rw [hg_diffS i₁' hi₁ j₁, hg_diff0 j₂] at hEq
      have hj2 : j₂.1 < 2 * k := j₂.2
      have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩)
      have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
      have hr2 := hr_lt (j₂.1 / 2) (by omega)
      split_ifs at hEq <;> omega
    | succ i₂' =>
      rw [hg_diffS i₁' hi₁ j₁, hg_diffS i₂' hi₂ j₂] at hEq
      have hv := hdiff hEq
      have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
      subst h1
      have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
      subst h2; rfl

private lemma hasGDL_cons_four_four {ks : List ℕ} (h : HasGDL ks) : HasGDL (4 :: 4 :: ks) := by
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  let m := ks.sum
  let c0 : ℕ → ℕ := fun j => if j = 0 then 0 else if j = 1 then m + 5 else if j = 2 then 1 else m + 7
  let c1 : ℕ → ℕ := fun j => if j = 0 then 2 else if j = 1 then m + 6 else if j = 2 then 3 else m + 4
  let g : Vert (4 :: 4 :: ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => c0 j.1
    | 1 => c1 j.1
    | i' + 2 => f ⟨⟨i', by simpa using hi⟩, j⟩ + 4
  have hg_bound : ∀ v, g v < (4 :: 4 :: ks).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change c0 j.1 < 4 + (4 + m)
      have hj : j.1 < 4 := j.2
      dsimp only [c0]; split_ifs <;> omega
    | succ i =>
      cases i with
      | zero =>
        change c1 j.1 < 4 + (4 + m)
        have hj : j.1 < 4 := j.2
        dsimp only [c1]; split_ifs <;> omega
      | succ i' =>
        have := hbound ⟨⟨i', by simpa using hi⟩, j⟩
        change f ⟨⟨i', by simpa using hi⟩, j⟩ + 4 < 4 + (4 + m)
        omega
  have hg_inj : Function.Injective g := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change c0 j₁.1 = c0 j₂.1 at hEq
        have hj1 : j₁.1 < 4 := j₁.2; have hj2 : j₂.1 < 4 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂ =>
        cases i₂ with
        | zero =>
          change c0 j₁.1 = c1 j₂.1 at hEq
          have hj1 : j₁.1 < 4 := j₁.2; have hj2 : j₂.1 < 4 := j₂.2
          dsimp only [c0, c1] at hEq; split_ifs at hEq <;> omega
        | succ i₂' =>
          change c0 j₁.1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 4 at hEq
          have := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
          dsimp only [c0] at hEq; split_ifs at hEq <;> omega
    | succ i₁ =>
      cases i₁ with
      | zero =>
        cases i₂ with
        | zero =>
          change c1 j₁.1 = c0 j₂.1 at hEq
          have hj1 : j₁.1 < 4 := j₁.2; have hj2 : j₂.1 < 4 := j₂.2
          dsimp only [c0, c1] at hEq; split_ifs at hEq <;> omega
        | succ i₂ =>
          cases i₂ with
          | zero =>
            change c1 j₁.1 = c1 j₂.1 at hEq
            have hj1 : j₁.1 < 4 := j₁.2; have hj2 : j₂.1 < 4 := j₂.2
            have hj : j₁ = j₂ := Fin.ext (by dsimp only [c1] at hEq; split_ifs at hEq <;> omega)
            subst hj; rfl
          | succ i₂' =>
            change c1 j₁.1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 4 at hEq
            have := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
            dsimp only [c1] at hEq; split_ifs at hEq <;> omega
      | succ i₁' =>
        cases i₂ with
        | zero =>
          change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 4 = c0 j₂.1 at hEq
          have := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
          dsimp only [c0] at hEq; split_ifs at hEq <;> omega
        | succ i₂ =>
          cases i₂ with
          | zero =>
            change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 4 = c1 j₂.1 at hEq
            have := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
            dsimp only [c1] at hEq; split_ifs at hEq <;> omega
          | succ i₂' =>
            change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 4 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 4 at hEq
            have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ by omega)
            have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
            subst h1
            have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
            subst h2; rfl
  have hg_diff0 : ∀ j : Fin 4,
      (g (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - g ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then (m + 5 : ℤ) else if j.1 = 1 then -(m + 4 : ℤ)
        else if j.1 = 2 then (m + 6 : ℤ) else -(m + 7 : ℤ) := by
    intro ⟨j, hj⟩
    change (c0 (finRotate 4 ⟨j, hj⟩).1 : ℤ) - (c0 j : ℤ) = _
    rw [finRotate_val]
    interval_cases j <;> simp [c0] <;> omega
  have hg_diff1 : ∀ j : Fin 4,
      (g (next ⟨⟨1, by simp⟩, j⟩) : ℤ) - g ⟨⟨1, by simp⟩, j⟩ =
        if j.1 = 0 then (m + 4 : ℤ) else if j.1 = 1 then -(m + 3 : ℤ)
        else if j.1 = 2 then (m + 1 : ℤ) else -(m + 2 : ℤ) := by
    intro ⟨j, hj⟩
    change (c1 (finRotate 4 ⟨j, hj⟩).1 : ℤ) - (c1 j : ℤ) = _
    rw [finRotate_val]
    interval_cases j <;> simp [c1] <;> omega
  have hg_diffS : ∀ (i' : ℕ) (hi : i' + 2 < (4 :: 4 :: ks).length) (j : Fin (ks[i']'(by simpa using hi))),
      (g (next ⟨⟨i' + 2, hi⟩, j⟩) : ℤ) - g ⟨⟨i' + 2, hi⟩, j⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i', by simpa using hi⟩, j⟩) + 4 : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, j⟩ + 4 : ℕ) : ℤ) = _
    omega
  refine hasGDL_of_nat g hg_bound hg_inj ?_
  intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero =>
    cases i₂ with
    | zero =>
      rw [hg_diff0 j₁, hg_diff0 j₂] at hEq
      have hj1 : j₁.1 < 4 := j₁.2; have hj2 : j₂.1 < 4 := j₂.2
      have hj : j₁ = j₂ := Fin.ext (by split_ifs at hEq <;> omega)
      subst hj; rfl
    | succ i₂ =>
      cases i₂ with
      | zero =>
        rw [hg_diff0 j₁, hg_diff1 j₂] at hEq
        split_ifs at hEq <;> omega
      | succ i₂' =>
        rw [hg_diff0 j₁, hg_diffS i₂' hi₂ j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩)
        have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
        split_ifs at hEq <;> omega
  | succ i₁ =>
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hg_diff1 j₁, hg_diff0 j₂] at hEq
        split_ifs at hEq <;> omega
      | succ i₂ =>
        cases i₂ with
        | zero =>
          rw [hg_diff1 j₁, hg_diff1 j₂] at hEq
          have hj1 : j₁.1 < 4 := j₁.2; have hj2 : j₂.1 < 4 := j₂.2
          have hj : j₁ = j₂ := Fin.ext (by split_ifs at hEq <;> omega)
          subst hj; rfl
        | succ i₂' =>
          rw [hg_diff1 j₁, hg_diffS i₂' hi₂ j₂] at hEq
          have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩)
          have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
          split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hg_diffS i₁' hi₁ j₁, hg_diff0 j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩)
        have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
        split_ifs at hEq <;> omega
      | succ i₂ =>
        cases i₂ with
        | zero =>
          rw [hg_diffS i₁' hi₁ j₁, hg_diff1 j₂] at hEq
          have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩)
          have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
          split_ifs at hEq <;> omega
        | succ i₂' =>
          rw [hg_diffS i₁' hi₁ j₁, hg_diffS i₂' hi₂ j₂] at hEq
          have hv := hdiff hEq
          have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
          subst h1
          have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
          subst h2; rfl

/-! ### 4. Ping-Pong Pumping Lemma (subdividing cycle 0 by +2 indefinitely) -/

private lemma ping_pong_A_to_B {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hA1 : f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 1)
    (hA2 : f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 1) :
    ∃ f' : Vert ((k + 2) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨k + 1, by simp⟩⟩ = 0 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = ((k + 2) :: rest).sum - 2 ∧
      (∀ v, (f' (next v) : ℤ) - f' v = -1 → ∃ u, (f (next u) : ℤ) - f u = -1) := by
  let m := (k :: rest).sum
  have hm : 2 ≤ m := by simp [m]; omega
  let f' : Vert ((k + 2) :: rest) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 =>
      if hj : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩ + 1
      else if j.1 = k then m + 1
      else 0
    | i' + 1 => f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1
  have hno_max : ∀ u : Vert (k :: rest), (f (next u) : ℤ) - f u ≠ (m - 1 : ℤ) := by
    intro u hEq
    have hu1 := hbound (next u)
    have hu2 := hbound u
    have hfu : f u = 0 := by omega
    have hfnu : f (next u) = m - 1 := by omega
    have hnu : next u = ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := hinj (by rw [hfnu, hA2])
    rcases u with ⟨⟨ui, hui⟩, uj⟩
    have hui0 : ui = 0 := by
      have := congrArg (fun x => x.1.1) hnu
      simpa [next] using this
    subst hui0
    have huj : (finRotate ((k :: rest)[0]) uj).1 = 0 := congrArg (fun x => x.2.1) hnu
    rw [finRotate_val] at huj
    have huj_lt : uj.1 < k := uj.2
    have huj_last : uj.1 = k - 1 := by
      change (if uj.1 + 1 < k then uj.1 + 1 else 0) = 0 at huj
      split_ifs at huj <;> omega
    have heq_u : (⟨⟨0, hui⟩, uj⟩ : Vert (k :: rest)) = ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext huj_last))
    rw [heq_u, hA1] at hfu
    omega
  have hf'_bound : ∀ v, f' v < ((k + 2) :: rest).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change (if hj : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩ + 1 else if j.1 = k then m + 1 else 0) < (k + 2) + rest.sum
      split_ifs with hj
      · have := hbound ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩; rw [List.sum_cons] at this; omega
      · change m + 1 < (k + 2) + rest.sum; simp only [m, List.sum_cons]; omega
      · omega
    | succ i' =>
      have := hbound ⟨⟨i' + 1, by simpa using hi⟩, j⟩
      change f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 < (k + 2) + rest.sum
      rw [List.sum_cons] at this; omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change (if hj : j₁.1 < k then f ⟨⟨0, by simp⟩, ⟨j₁.1, hj⟩⟩ + 1 else if j₁.1 = k then m + 1 else 0) =
          (if hj : j₂.1 < k then f ⟨⟨0, by simp⟩, ⟨j₂.1, hj⟩⟩ + 1 else if j₂.1 = k then m + 1 else 0) at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases h1 : j₁.1 < k <;> by_cases h2 : j₂.1 < k
          · rw [dif_pos h1, dif_pos h2] at hEq
            have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩ = f ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩ by omega)
            exact congrArg (fun x => x.2.1) hv
          · rw [dif_pos h1, dif_neg h2] at hEq
            have := hbound ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩; split_ifs at hEq <;> omega
          · rw [dif_neg h1, dif_pos h2] at hEq
            have := hbound ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩; split_ifs at hEq <;> omega
          · rw [dif_neg h1, dif_neg h2] at hEq
            split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        change (if hj : j₁.1 < k then f ⟨⟨0, by simp⟩, ⟨j₁.1, hj⟩⟩ + 1 else if j₁.1 = k then m + 1 else 0) =
          f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hb := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases h1 : j₁.1 < k
        · rw [dif_pos h1] at hEq
          have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩ = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg h1] at hEq
          split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 =
          (if hj : j₂.1 < k then f ⟨⟨0, by simp⟩, ⟨j₂.1, hj⟩⟩ + 1 else if j₂.1 = k then m + 1 else 0) at hEq
        have hb := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases h2 : j₂.1 < k
        · rw [dif_pos h2] at hEq
          have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ = f ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩ by omega)
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg h2] at hEq
          split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin (k + 2),
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if hlt : j.1 < k - 1 then
          (f (next ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩) : ℤ) - f ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩
        else if j.1 = k - 1 then (m - 1 : ℤ)
        else if j.1 = k then -(m + 1 : ℤ)
        else (m : ℤ) := by
    intro j
    have hj : j.1 < k + 2 := j.2
    change ((if h1 : (finRotate (k + 2) j).1 < k then f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1, h1⟩⟩ + 1
        else if (finRotate (k + 2) j).1 = k then m + 1 else 0 : ℕ) : ℤ) -
      ((if h2 : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, h2⟩⟩ + 1
        else if j.1 = k then m + 1 else 0 : ℕ) : ℤ) = _
    by_cases h1 : j.1 < k - 1
    · rw [dif_pos h1]
      have hrot1 : (finRotate (k + 2) j).1 = j.1 + 1 := by rw [finRotate_val]; split_ifs <;> omega
      have hrot2 : (finRotate k ⟨j.1, by omega⟩).1 = j.1 + 1 := by
        rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
      have hj1 : (finRotate (k + 2) j).1 < k := by omega
      have hjk : j.1 < k := by omega
      rw [dif_pos hj1, dif_pos hjk]
      have hfin : (⟨(finRotate (k + 2) j).1, hj1⟩ : Fin k) = finRotate k ⟨j.1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; rw [hrot1, hrot2])
      have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1, hj1⟩⟩ =
          f (next ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩) := by
        congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
      rw [hEq1]; omega
    · rw [dif_neg h1]
      by_cases h2 : j.1 = k - 1
      · rw [if_pos h2]
        have hrot : (finRotate (k + 2) j).1 = k := by rw [finRotate_val]; split_ifs <;> omega
        have hjk : j.1 < k := by omega
        have hnlt : ¬ (finRotate (k + 2) j).1 < k := by omega
        rw [dif_neg hnlt, if_pos hrot, dif_pos hjk]
        have hfin : (⟨j.1, hjk⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext h2
        rw [hfin, hA1]; omega
      · rw [if_neg h2]
        by_cases h3 : j.1 = k
        · rw [if_pos h3]
          have hrot : (finRotate (k + 2) j).1 = k + 1 := by rw [finRotate_val]; split_ifs <;> omega
          have hnlt1 : ¬ (finRotate (k + 2) j).1 < k := by omega
          have hne1 : (finRotate (k + 2) j).1 ≠ k := by omega
          have hnlt2 : ¬ j.1 < k := by omega
          rw [dif_neg hnlt1, if_neg hne1, dif_neg hnlt2, if_pos h3]
          omega
        · rw [if_neg h3]
          have h4 : j.1 = k + 1 := by omega
          have hrot : (finRotate (k + 2) j).1 = 0 := by rw [finRotate_val]; split_ifs <;> omega
          have hlt0 : (finRotate (k + 2) j).1 < k := by omega
          have hnlt2 : ¬ j.1 < k := by omega
          rw [dif_pos hlt0, dif_neg hnlt2, if_neg h3]
          have hfin : (⟨(finRotate (k + 2) j).1, hlt0⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hrot
          rw [hfin, hA2]; omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < ((k + 2) :: rest).length)
      (j : Fin (rest[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    dsimp only at hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 < k - 1 <;> by_cases a2 : j₂.1 < k - 1
          · rw [dif_pos a1, dif_pos a2] at hEq
            have hv := hdiff hEq
            exact congrArg (fun x => x.2.1) hv
          · rw [dif_pos a1, dif_neg a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1, by simp; omega⟩⟩
            split_ifs at hEq
            · exact absurd hEq (hno_max _)
            · omega
            · omega
          · rw [dif_neg a1, dif_pos a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1, by simp; omega⟩⟩
            split_ifs at hEq
            · exact absurd hEq.symm (hno_max _)
            · omega
            · omega
          · rw [dif_neg a1, dif_neg a2] at hEq
            split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩)
        have hb2 := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 < k - 1
        · rw [dif_pos a1] at hEq
          have hv := hdiff hEq
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg a1] at hEq
          split_ifs at hEq
          · exact absurd hEq.symm (hno_max _)
          · omega
          · omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩)
        have hb2 := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 < k - 1
        · rw [dif_pos a2] at hEq
          have hv := hdiff hEq
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg a2] at hEq
          split_ifs at hEq
          · exact absurd hEq (hno_max _)
          · omega
          · omega
      | succ i₂' =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hv := hdiff hEq
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  · change (if hj : k + 1 < k then _ else if k + 1 = k then m + 1 else 0) = 0
    simp
  · change (if hj : 0 < k then f ⟨⟨0, by simp⟩, ⟨0, hj⟩⟩ + 1 else _) = (k + 2) + rest.sum - 2
    rw [dif_pos (by omega : 0 < k), hA2]
    simp only [List.sum_cons]; omega
  · intro ⟨⟨i, hi⟩, j⟩ hEq
    cases i with
    | zero =>
      rw [hf'_diff0 j] at hEq
      by_cases a1 : j.1 < k - 1
      · rw [dif_pos a1] at hEq
        exact ⟨⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩, hEq⟩
      · rw [dif_neg a1] at hEq
        split_ifs at hEq <;> omega
    | succ i' =>
      rw [hf'_diffS i' hi j] at hEq
      exact ⟨⟨⟨i' + 1, by simpa using hi⟩, j⟩, hEq⟩

private lemma ping_pong_B_to_A {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hB1 : f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 0)
    (hB2 : f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 2) :
    ∃ f' : Vert ((k + 2) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨k + 1, by simp⟩⟩ = 1 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = ((k + 2) :: rest).sum - 1 ∧
      (∀ v, (f' (next v) : ℤ) - f' v = -1 → ∃ u, (f (next u) : ℤ) - f u = -1) := by
  let m := (k :: rest).sum
  have hm : 2 ≤ m := by simp [m]; omega
  let f' : Vert ((k + 2) :: rest) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 =>
      if j.1 = 0 then m + 1
      else if j.1 = 1 then 0
      else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩ + 1
    | i' + 1 => f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1
  have hno_max : ∀ u : Vert (k :: rest), (f (next u) : ℤ) - f u ≠ (m - 1 : ℤ) := by
    intro u hEq
    have hu1 := hbound (next u)
    have hu2 := hbound u
    have hfu : f u = 0 := by omega
    have hfnu : f (next u) = m - 1 := by omega
    have hu : u = ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := hinj (by rw [hfu, hB1])
    have hrot : next (⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ : Vert (k :: rest)) =
        ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      change (finRotate k ⟨k - 1, by omega⟩).1 = 0
      rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
    rw [hu, hrot, hB2] at hfnu
    omega
  have hf'_bound : ∀ v, f' v < ((k + 2) :: rest).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change (if j.1 = 0 then m + 1 else if j.1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩ + 1) < (k + 2) + rest.sum
      split_ifs
      · change m + 1 < (k + 2) + rest.sum; simp only [m, List.sum_cons]; omega
      · omega
      · have := hbound ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩
        rw [List.sum_cons] at this; omega
    | succ i' =>
      have := hbound ⟨⟨i' + 1, by simpa using hi⟩, j⟩
      change f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 < (k + 2) + rest.sum
      rw [List.sum_cons] at this; omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change (if j₁.1 = 0 then m + 1 else if j₁.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ + 1) =
          (if j₂.1 = 0 then m + 1 else if j₂.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ + 1) at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 = 0 <;> by_cases a2 : j₂.1 = 0
          · omega
          · rw [if_pos a1, if_neg a2] at hEq
            by_cases b2 : j₂.1 = 1
            · rw [if_pos b2] at hEq; omega
            · rw [if_neg b2] at hEq; have := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩; omega
          · rw [if_neg a1, if_pos a2] at hEq
            by_cases b1 : j₁.1 = 1
            · rw [if_pos b1] at hEq; omega
            · rw [if_neg b1] at hEq; have := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩; omega
          · rw [if_neg a1, if_neg a2] at hEq
            by_cases b1 : j₁.1 = 1 <;> by_cases b2 : j₂.1 = 1
            · omega
            · rw [if_pos b1, if_neg b2] at hEq; omega
            · rw [if_neg b1, if_pos b2] at hEq; omega
            · rw [if_neg b1, if_neg b2] at hEq
              have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩ =
                  f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩ by omega)
              have := congrArg (fun x => x.2.1) hv
              simp at this; omega)
        subst hj; rfl
      | succ i₂' =>
        change (if j₁.1 = 0 then m + 1 else if j₁.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ + 1) =
          f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hb := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 = 0
        · rw [if_pos a1] at hEq; omega
        · rw [if_neg a1] at hEq
          by_cases b1 : j₁.1 = 1
          · rw [if_pos b1] at hEq; omega
          · rw [if_neg b1] at hEq
            have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ =
                f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
            have h10 := congrArg (fun x => x.1.1) hv; simp at h10
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 =
          (if j₂.1 = 0 then m + 1 else if j₂.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ + 1) at hEq
        have hb := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 = 0
        · rw [if_pos a2] at hEq; omega
        · rw [if_neg a2] at hEq
          by_cases b2 : j₂.1 = 1
          · rw [if_pos b2] at hEq; omega
          · rw [if_neg b2] at hEq
            have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ =
                f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ by omega)
            have h10 := congrArg (fun x => x.1.1) hv; simp at h10
      | succ i₂' =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ =
            f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin (k + 2),
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then -(m + 1 : ℤ)
        else if j.1 = 1 then (m - 1 : ℤ)
        else if j.1 = k + 1 then (m : ℤ)
        else (f (next ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩) : ℤ) -
          f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩ := by
    intro j
    have hj : j.1 < k + 2 := j.2
    change ((if (finRotate (k + 2) j).1 = 0 then m + 1 else if (finRotate (k + 2) j).1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ + 1 : ℕ) : ℤ) -
      ((if j.1 = 0 then m + 1 else if j.1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ + 1 : ℕ) : ℤ) = _
    by_cases h0 : j.1 = 0
    · rw [if_pos h0]
      have hrot : (finRotate (k + 2) j).1 = 1 := by rw [finRotate_val]; split_ifs <;> omega
      rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0), if_pos hrot, if_pos h0]
      omega
    · rw [if_neg h0]
      by_cases h1 : j.1 = 1
      · rw [if_pos h1]
        have hrot : (finRotate (k + 2) j).1 = 2 := by rw [finRotate_val]; split_ifs <;> omega
        rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0),
          if_neg (by omega : (finRotate (k + 2) j).1 ≠ 1), if_neg h0, if_pos h1]
        have hfin : (⟨(finRotate (k + 2) j).1 - 2, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_mk]; omega)
        have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
            f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := by
          congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
        rw [hEq1, hB2]; omega
      · rw [if_neg h1]
        by_cases hlast : j.1 = k + 1
        · rw [if_pos hlast]
          have hrot : (finRotate (k + 2) j).1 = 0 := by rw [finRotate_val]; split_ifs <;> omega
          rw [if_pos hrot, if_neg h0, if_neg h1]
          have hfin : (⟨j.1 - 2, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; omega)
          have hEq1 : f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
              f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := by
            congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
          rw [hEq1, hB1]; omega
        · rw [if_neg hlast]
          have hrot : (finRotate (k + 2) j).1 = j.1 + 1 := by rw [finRotate_val]; split_ifs <;> omega
          rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0),
            if_neg (by omega : (finRotate (k + 2) j).1 ≠ 1), if_neg h0, if_neg h1]
          have hrotk : (finRotate k ⟨j.1 - 2, by omega⟩).1 = j.1 - 1 := by
            rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
          have hfin : (⟨(finRotate (k + 2) j).1 - 2, by omega⟩ : Fin k) =
              finRotate k ⟨j.1 - 2, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; rw [hrot, hrotk]; omega)
          have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
              f (next ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩) := by
            congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
          rw [hEq1]; omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < ((k + 2) :: rest).length)
      (j : Fin (rest[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    dsimp only at hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 = 0 <;> by_cases a2 : j₂.1 = 0
          · omega
          · rw [if_pos a1, if_neg a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩
            split_ifs at hEq <;> omega
          · rw [if_neg a1, if_pos a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩
            split_ifs at hEq <;> omega
          · rw [if_neg a1, if_neg a2] at hEq
            by_cases b1 : j₁.1 = 1 <;> by_cases b2 : j₂.1 = 1
            · omega
            · rw [if_pos b1, if_neg b2] at hEq
              by_cases c2 : j₂.1 = k + 1
              · rw [if_pos c2] at hEq; omega
              · rw [if_neg c2] at hEq; exact absurd hEq.symm (hno_max _)
            · rw [if_neg b1, if_pos b2] at hEq
              by_cases c1 : j₁.1 = k + 1
              · rw [if_pos c1] at hEq; omega
              · rw [if_neg c1] at hEq; exact absurd hEq (hno_max _)
            · rw [if_neg b1, if_neg b2] at hEq
              by_cases c1 : j₁.1 = k + 1 <;> by_cases c2 : j₂.1 = k + 1
              · omega
              · rw [if_pos c1, if_neg c2] at hEq
                have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩)
                have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩
                omega
              · rw [if_neg c1, if_pos c2] at hEq
                have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩)
                have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩
                omega
              · rw [if_neg c1, if_neg c2] at hEq
                have hv := hdiff hEq
                have := congrArg (fun x => x.2.1) hv
                simp at this; omega)
        subst hj; rfl
      | succ i₂' =>
        rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩)
        have hb2 := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 = 0
        · rw [if_pos a1] at hEq; omega
        · rw [if_neg a1] at hEq
          by_cases b1 : j₁.1 = 1
          · rw [if_pos b1] at hEq; exact absurd hEq.symm (hno_max _)
          · rw [if_neg b1] at hEq
            by_cases c1 : j₁.1 = k + 1
            · rw [if_pos c1] at hEq; omega
            · rw [if_neg c1] at hEq
              have hv := hdiff hEq
              have h10 := congrArg (fun x => x.1.1) hv; simp at h10
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩)
        have hb2 := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 = 0
        · rw [if_pos a2] at hEq; omega
        · rw [if_neg a2] at hEq
          by_cases b2 : j₂.1 = 1
          · rw [if_pos b2] at hEq; exact absurd hEq (hno_max _)
          · rw [if_neg b2] at hEq
            by_cases c2 : j₂.1 = k + 1
            · rw [if_pos c2] at hEq; omega
            · rw [if_neg c2] at hEq
              have hv := hdiff hEq
              have h10 := congrArg (fun x => x.1.1) hv; simp at h10
      | succ i₂' =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hv := hdiff hEq
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  · change (if k + 1 = 0 then m + 1 else if k + 1 = 1 then 0
      else f ⟨⟨0, by simp⟩, ⟨k + 1 - 2, by simp; omega⟩⟩ + 1) = 1
    rw [if_neg (by omega), if_neg (by omega)]
    have hEq1 : f ⟨⟨0, by simp⟩, ⟨k + 1 - 2, by simp; omega⟩⟩ =
        f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := rfl
    rw [hEq1, hB1]
  · change m + 1 = (k + 2) + rest.sum - 1
    simp only [m, List.sum_cons]; omega
  · intro ⟨⟨i, hi⟩, j⟩ hEq
    cases i with
    | zero =>
      rw [hf'_diff0 j] at hEq
      by_cases a1 : j.1 = 0
      · rw [if_pos a1] at hEq; omega
      · rw [if_neg a1] at hEq
        by_cases b1 : j.1 = 1
        · rw [if_pos b1] at hEq; omega
        · rw [if_neg b1] at hEq
          by_cases c1 : j.1 = k + 1
          · rw [if_pos c1] at hEq; omega
          · rw [if_neg c1] at hEq
            exact ⟨⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at this ⊢; omega⟩⟩, hEq⟩
    | succ i' =>
      rw [hf'_diffS i' hi j] at hEq
      exact ⟨⟨⟨i' + 1, by simpa using hi⟩, j⟩, hEq⟩

private lemma ping_pong_iter {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k) (t : ℕ)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hstate : (f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 1 ∧
               f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 1) ∨
              (f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 0 ∧
               f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 2))
    (hno_neg1 : ∀ v, (f (next v) : ℤ) - f v ≠ -1) :
    ∃ f' : Vert ((k + 2 * t) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2 * t) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      (∀ v, (f' (next v) : ℤ) - f' v ≠ -1) := by
  induction t generalizing k f with
  | zero =>
    exact ⟨f, hbound, hinj, hdiff, hno_neg1⟩
  | succ t ih =>
    have heq : k + 2 + 2 * t = k + 2 * (t + 1) := by omega
    rw [← heq]
    rcases hstate with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
    · rcases ping_pong_A_to_B hk f hbound hinj hdiff hA1 hA2 with
        ⟨f1, hb1, hi1, hd1, hs1, hs2, hneg1⟩
      exact ih (by omega : 2 ≤ k + 2) f1 hb1 hi1 hd1 (Or.inr ⟨hs1, hs2⟩)
        (fun v hv => by rcases hneg1 v hv with ⟨u, hu⟩; exact hno_neg1 u hu)
    · rcases ping_pong_B_to_A hk f hbound hinj hdiff hB1 hB2 with
        ⟨f1, hb1, hi1, hd1, hs1, hs2, hneg1⟩
      exact ih (by omega : 2 ≤ k + 2) f1 hb1 hi1 hd1 (Or.inl ⟨hs1, hs2⟩)
        (fun v hv => by rcases hneg1 v hv with ⟨u, hu⟩; exact hno_neg1 u hu)

private lemma ping_pong_iter_gdl {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k) (t : ℕ)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hstate : (f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 1 ∧
               f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 1) ∨
              (f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 0 ∧
               f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 2)) :
    HasGDL ((k + 2 * t) :: rest) := by
  induction t generalizing k f with
  | zero => exact hasGDL_of_nat f hbound hinj hdiff
  | succ t ih =>
    have heq : k + 2 + 2 * t = k + 2 * (t + 1) := by omega
    rw [← heq]
    rcases hstate with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
    · rcases ping_pong_A_to_B hk f hbound hinj hdiff hA1 hA2 with
        ⟨f1, hb1, hi1, hd1, hs1, hs2, _⟩
      exact ih (by omega) f1 hb1 hi1 hd1 (Or.inr ⟨hs1, hs2⟩)
    · rcases ping_pong_B_to_A hk f hbound hinj hdiff hB1 hB2 with
        ⟨f1, hb1, hi1, hd1, hs1, hs2, _⟩
      exact ih (by omega) f1 hb1 hi1 hd1 (Or.inl ⟨hs1, hs2⟩)

/-! ### 5. Base witnesses, Master Extension (+C_3), and all 1- and 2-odd-circuit cases -/

private lemma hasGDL_four : HasGDL [4] := by
  let f : Vert [4] → ℕ := fun v =>
    match v.2.1 with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  refine hasGDL_of_nat f ?_ ?_ ?_
  · intro ⟨i, j⟩; fin_cases i; fin_cases j <;> decide
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> decide

private lemma hasGDL_two_two_three : HasGDL [2, 2, 3] := by
  let f : Vert [2, 2, 3] → ℕ := fun ⟨i, j⟩ =>
    match i.1, j.1 with
    | 0, 0 => 0 | 0, _ => 3
    | 1, 0 => 2 | 1, _ => 4
    | _, 0 => 1 | _, 1 => 5 | _, _ => 6
  refine hasGDL_of_nat f ?_ ?_ ?_
  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

private lemma hasGDL_four_four_three : HasGDL [4, 4, 3] := by
  let f : Vert [4, 4, 3] → ℕ := fun ⟨i, j⟩ =>
    match i.1, j.1 with
    | 0, 0 => 5 | 0, 1 => 6 | 0, 2 => 0 | 0, _ => 2
    | 1, 0 => 7 | 1, 1 => 3 | 1, 2 => 10 | 1, _ => 8
    | _, 0 => 1 | _, 1 => 9 | _, _ => 4
  refine hasGDL_of_nat f ?_ ?_ ?_
  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

private lemma hasGDL_three_three : HasGDL [3, 3] := by
  let f : Vert [3, 3] → ℕ := fun ⟨i, j⟩ =>
    match i.1, j.1 with
    | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 3
    | _, 0 => 2 | _, 1 => 5 | _, _ => 4
  refine hasGDL_of_nat f ?_ ?_ ?_
  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

private lemma hasGDL_even_three (t : ℕ) (ht : 2 ≤ t) : HasGDL [2 * t, 3] := by
  let f : Vert [4, 3] → ℕ := fun ⟨i, j⟩ =>
    match i.1, j.1 with
    | 0, 0 => 6 | 0, 1 => 0 | 0, 2 => 3 | 0, _ => 1
    | _, 0 => 2 | _, 1 => 4 | _, _ => 5
  have hres := ping_pong_iter_gdl (by omega : 2 ≤ 4) (t - 2) f
    (by intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide)
    (by intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide)
    (by intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide)
    (Or.inl ⟨rfl, rfl⟩)
  have heq : 4 + 2 * (t - 2) = 2 * t := by omega
  rwa [heq] at hres

private lemma hasGDL_four_odd (t : ℕ) (ht : 1 ≤ t) : HasGDL [4, 2 * t + 1] := by
  let f : Vert [3, 4] → ℕ := fun ⟨i, j⟩ =>
    match i.1, j.1 with
    | 0, 0 => 6 | 0, 1 => 3 | 0, _ => 1
    | _, 0 => 0 | _, 1 => 2 | _, 2 => 5 | _, _ => 4
  have hres := ping_pong_iter_gdl (by omega : 2 ≤ 3) (t - 1) f
    (by intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide)
    (by intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide)
    (by intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide)
    (Or.inl ⟨rfl, rfl⟩)
  have heq : 3 + 2 * (t - 1) = 2 * t + 1 := by omega
  rw [heq] at hres
  exact hasGDL_perm (List.Perm.swap 4 (2 * t + 1) []) hres

private lemma exists_odd_single_no_neg1 (a : ℕ) (ha : 2 ≤ a) :
    ∃ f : Vert [2 * a + 1] → ℕ,
      (∀ v, f v < [2 * a + 1].sum) ∧
      Function.Injective f ∧
      (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
      (∀ v, (f (next v) : ℤ) - f v ≠ -1) := by
  let f : Vert [5] → ℕ := fun ⟨_, j⟩ =>
    match j.1 with | 0 => 4 | 1 => 0 | 2 => 2 | 3 => 3 | _ => 1
  have hres := ping_pong_iter (by omega : 2 ≤ 5) (a - 2) f
    (by intro ⟨i, j⟩; fin_cases i; fin_cases j <;> decide)
    (by intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> decide)
    (by intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> decide)
    (Or.inl ⟨rfl, rfl⟩)
    (by intro ⟨i, j⟩; fin_cases i; fin_cases j <;> decide)
  have heq : 5 + 2 * (a - 2) = 2 * a + 1 := by omega
  rwa [heq] at hres

private lemma hasGDL_single (n : ℕ) (hn : 2 ≤ n) (hne3 : n ≠ 3) : HasGDL [n] := by
  by_cases hev : n % 2 = 0
  · by_cases h2 : n = 2
    · subst h2; exact hasGDL_cons_two hasGDL_nil
    · by_cases h4 : n = 4
      · subst h4; exact hasGDL_four
      · have hk : 3 ≤ n / 2 := by omega
        have heq : 2 * (n / 2) = n := by omega
        rw [← heq]
        exact hasGDL_cons_two_mul (n / 2) hk hasGDL_nil
  · have ha : 2 ≤ n / 2 := by omega
    have heq : 2 * (n / 2) + 1 = n := by omega
    rw [← heq]
    rcases exists_odd_single_no_neg1 (n / 2) ha with ⟨f, hb, hi, hd, _⟩
    exact hasGDL_of_nat f hb hi hd

private lemma hasGDL_cons_three_of_no_pos1 {ks : List ℕ} (hm : 1 ≤ ks.sum)
    (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hno1 : ∀ v, (f (next v) : ℤ) - f v ≠ 1) :
    ∃ f' : Vert (3 :: ks) → ℕ,
      (∀ v, f' v < (3 :: ks).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩ = 0 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = (3 :: ks).sum - 2 := by
  let m := ks.sum
  let c0 : ℕ → ℕ := fun j => if j = 0 then m + 1 else if j = 1 then m + 2 else 0
  let f' : Vert (3 :: ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => c0 j.1
    | i' + 1 => f ⟨⟨i', by simpa using hi⟩, j⟩ + 1
  have hf'_bound : ∀ v, f' v < (3 :: ks).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change c0 j.1 < 3 + m
      dsimp only [c0]; split_ifs <;> omega
    | succ i' =>
      have := hbound ⟨⟨i', by simpa using hi⟩, j⟩
      change f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 < 3 + m
      omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change c0 j₁.1 = c0 j₂.1 at hEq
        have hj1 : j₁.1 < 3 := j₁.2; have hj2 : j₂.1 < 3 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        change c0 j₁.1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
        dsimp only [c0] at hEq; split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = c0 j₂.1 at hEq
        have := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
        dsimp only [c0] at hEq; split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin 3,
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then 1 else if j.1 = 1 then -(m + 2 : ℤ) else (m + 1 : ℤ) := by
    intro ⟨j, hj⟩
    change (c0 (finRotate 3 ⟨j, hj⟩).1 : ℤ) - (c0 j : ℤ) = _
    rw [finRotate_val]
    interval_cases j <;> simp [c0] <;> omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < (3 :: ks).length) (j : Fin (ks[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i', by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, rfl, by change m + 1 = 3 + m - 2; omega⟩
  intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero =>
    cases i₂ with
    | zero =>
      rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
      have hj1 : j₁.1 < 3 := j₁.2; have hj2 : j₂.1 < 3 := j₂.2
      have hj : j₁ = j₂ := Fin.ext (by split_ifs at hEq <;> omega)
      subst hj; rfl
    | succ i₂' =>
      rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩)
      have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
      split_ifs at hEq
      · exact absurd hEq.symm (hno1 _)
      · omega
      · omega
  | succ i₁' =>
    cases i₂ with
    | zero =>
      rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩)
      have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
      split_ifs at hEq
      · exact absurd hEq (hno1 _)
      · omega
      · omega
    | succ i₂' =>
      rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
      have hv := hdiff hEq
      have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
      subst h1
      have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
      subst h2; rfl

private lemma hasGDL_odd_odd (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasGDL [2 * a + 1, 2 * b + 1] := by
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hb1 : b = 1
    · subst hb1; exact hasGDL_three_three
    · have hb2 : 2 ≤ b := by omega
      rcases exists_odd_single_no_neg1 b hb2 with ⟨f, hbound, hinj, hdiff, hno_neg1⟩
      let m := [2 * b + 1].sum
      let f_rev : Vert [2 * b + 1] → ℕ := fun v => m - 1 - f v
      have hrev_bound : ∀ v, f_rev v < m := fun v => by have := hbound v; dsimp only [f_rev]; omega
      have hrev_inj : Function.Injective f_rev := fun u v hEq => by
        have := hbound u; have := hbound v; dsimp only [f_rev] at hEq; exact hinj (by omega)
      have hrev_diff_eq : ∀ v, (f_rev (next v) : ℤ) - f_rev v = -((f (next v) : ℤ) - f v) :=
        fun v => by have := hbound (next v); have := hbound v; dsimp only [f_rev]; omega
      have hrev_diff : Function.Injective fun v => (f_rev (next v) : ℤ) - f_rev v := by
        intro u v hEq; dsimp only at hEq; rw [hrev_diff_eq, hrev_diff_eq] at hEq
        exact hdiff (show (f (next u) : ℤ) - f u = (f (next v) : ℤ) - f v by omega)
      have hrev_no1 : ∀ v, (f_rev (next v) : ℤ) - f_rev v ≠ 1 := by
        intro v hEq; rw [hrev_diff_eq] at hEq; exact hno_neg1 v (by omega)
      rcases hasGDL_cons_three_of_no_pos1 (by simp) f_rev hrev_bound hrev_inj hrev_diff hrev_no1 with
        ⟨f', hb', hi', hd', _, _⟩
      exact hasGDL_of_nat f' hb' hi' hd'
  · have ha2 : 2 ≤ a := by omega
    rcases exists_odd_single_no_neg1 a ha2 with ⟨f, hbound, hinj, hdiff, hno_neg1⟩
    let m := [2 * a + 1].sum
    let f_rev : Vert [2 * a + 1] → ℕ := fun v => m - 1 - f v
    have hrev_bound : ∀ v, f_rev v < m := fun v => by have := hbound v; dsimp only [f_rev]; omega
    have hrev_inj : Function.Injective f_rev := fun u v hEq => by
      have := hbound u; have := hbound v; dsimp only [f_rev] at hEq; exact hinj (by omega)
    have hrev_diff_eq : ∀ v, (f_rev (next v) : ℤ) - f_rev v = -((f (next v) : ℤ) - f v) :=
      fun v => by have := hbound (next v); have := hbound v; dsimp only [f_rev]; omega
    have hrev_diff : Function.Injective fun v => (f_rev (next v) : ℤ) - f_rev v := by
      intro u v hEq; dsimp only at hEq; rw [hrev_diff_eq, hrev_diff_eq] at hEq
      exact hdiff (show (f (next u) : ℤ) - f u = (f (next v) : ℤ) - f v by omega)
    have hrev_no1 : ∀ v, (f_rev (next v) : ℤ) - f_rev v ≠ 1 := by
      intro v hEq; rw [hrev_diff_eq] at hEq; exact hno_neg1 v (by omega)
    rcases hasGDL_cons_three_of_no_pos1 (by simp) f_rev hrev_bound hrev_inj hrev_diff hrev_no1 with
      ⟨f', hb', hi', hd', hB1, hB2⟩
    have hres := ping_pong_iter_gdl (by omega : 2 ≤ 3) (b - 1) f' hb' hi' hd' (Or.inr ⟨hB1, hB2⟩)
    have heq : 3 + 2 * (b - 1) = 2 * b + 1 := by omega
    rw [heq] at hres
    exact hasGDL_perm (List.Perm.swap (2 * a + 1) (2 * b + 1) []) hres

/-! ### 6. Main reduction theorem -/

private lemma multiset_eq_singleton_iff_perm {ks : List ℕ} {a : ℕ} :
    (ks : Multiset ℕ) = {a} ↔ ks.Perm [a] := by
  constructor
  · intro h
    exact Multiset.coe_eq_coe.mp (by simpa using h)
  · intro h
    simpa using Multiset.coe_eq_coe.mpr h

private lemma multiset_eq_pair_iff_perm {ks : List ℕ} {a b : ℕ} :
    (ks : Multiset ℕ) = {a, b} ↔ ks.Perm [a, b] := by
  have heq : ({a, b} : Multiset ℕ) = ([a, b] : List ℕ) := rfl
  rw [heq, Multiset.coe_eq_coe]

private lemma exists_perm_cons_of_mem {ks : List ℕ} {a : ℕ} (ha : a ∈ ks) :
    ∃ rest : List ℕ, ks.Perm (a :: rest) :=
  ⟨ks.erase a, List.perm_cons_erase ha⟩

private lemma reduce_backward (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, ∀ ks : List ℕ, ks.length = n → (∀ k ∈ ks, 2 ≤ k) →
      ¬ ((ks : Multiset ℕ) = {3} ∨ (ks : Multiset ℕ) = {2, 3}) → HasGDL ks := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ks hlen hge hne
    by_cases hev : ∃ k ∈ ks, k % 2 = 0 ∧ k ≠ 4
    · rcases hev with ⟨k, hk_mem, hk_ev, hk_ne4⟩
      have hk_ge : 2 ≤ k := hge k hk_mem
      rcases exists_perm_cons_of_mem hk_mem with ⟨rest, hperm⟩
      have hlen_rest : rest.length < n := by
        have := hperm.length_eq; simp at this; omega
      have hge_rest : ∀ x ∈ rest, 2 ≤ x := fun x hx =>
        hge x (hperm.mem_iff.mpr (List.mem_cons_of_mem k hx))
      by_cases hbad : (rest : Multiset ℕ) = {3} ∨ (rest : Multiset ℕ) = {2, 3}
      · rcases hbad with h3 | h23
        · have hp3 : rest.Perm [3] := multiset_eq_singleton_iff_perm.mp h3
          have hks : ks.Perm [k, 3] := hperm.trans (hp3.cons k)
          by_cases hk2 : k = 2
          · subst hk2
            exact absurd (Or.inr (multiset_eq_pair_iff_perm.mpr hks)) hne
          · have ht : 3 ≤ k / 2 := by omega
            have heq : 2 * (k / 2) = k := by omega
            have hgoal : HasGDL [k, 3] := by
              rw [← heq]; exact hasGDL_even_three (k / 2) (by omega)
            exact hasGDL_perm hks.symm hgoal
        · have hp23 : rest.Perm [2, 3] := multiset_eq_pair_iff_perm.mp h23
          have hks : ks.Perm [k, 2, 3] := hperm.trans (hp23.cons k)
          by_cases hk2 : k = 2
          · subst hk2
            exact hasGDL_perm hks.symm hasGDL_two_two_three
          · have ht : 3 ≤ k / 2 := by omega
            have heq : 2 * (k / 2) = k := by omega
            have hgoal : HasGDL [2, k, 3] := by
              apply hasGDL_cons_two
              rw [← heq]; exact hasGDL_even_three (k / 2) (by omega)
            exact hasGDL_perm ((List.Perm.swap k 2 [3]).trans hks.symm) hgoal
      · have hrest_gdl : HasGDL rest := ih rest.length hlen_rest rest rfl hge_rest hbad
        have hcons : HasGDL (k :: rest) := by
          by_cases hk2 : k = 2
          · subst hk2; exact hasGDL_cons_two hrest_gdl
          · have ht : 3 ≤ k / 2 := by omega
            have heq : 2 * (k / 2) = k := by omega
            rw [← heq]; exact hasGDL_cons_two_mul (k / 2) ht hrest_gdl
        exact hasGDL_perm hperm.symm hcons
    · push Not at hev
      by_cases h4 : 4 ∈ ks
      · rcases exists_perm_cons_of_mem h4 with ⟨rest, hperm⟩
        by_cases h4' : 4 ∈ rest
        · rcases exists_perm_cons_of_mem h4' with ⟨rest2, hperm2⟩
          have hks : ks.Perm (4 :: 4 :: rest2) := hperm.trans (hperm2.cons 4)
          have hlen2 : rest2.length < n := by
            have := hks.length_eq; simp at this; omega
          have hge2 : ∀ x ∈ rest2, 2 ≤ x := fun x hx =>
            hge x (hks.mem_iff.mpr (by simp [hx]))
          by_cases hbad2 : (rest2 : Multiset ℕ) = {3} ∨ (rest2 : Multiset ℕ) = {2, 3}
          · rcases hbad2 with h3 | h23
            · have hp3 : rest2.Perm [3] := multiset_eq_singleton_iff_perm.mp h3
              have hks3 : ks.Perm [4, 4, 3] := hks.trans ((hp3.cons 4).cons 4)
              exact hasGDL_perm hks3.symm hasGDL_four_four_three
            · have hp23 : rest2.Perm [2, 3] := multiset_eq_pair_iff_perm.mp h23
              have h2mem : 2 ∈ ks := hks.mem_iff.mpr (by simp [hp23.mem_iff])
              exact absurd (hev 2 h2mem (by decide)) (by decide)
          · have hrest2_gdl : HasGDL rest2 := ih rest2.length hlen2 rest2 rfl hge2 hbad2
            exact hasGDL_perm hks.symm (hasGDL_cons_four_four hrest2_gdl)
        · have hodd : ∀ k ∈ rest, 3 ≤ k ∧ k % 2 = 1 := by
            intro k hk
            have hk_mem : k ∈ ks := hperm.mem_iff.mpr (List.mem_cons_of_mem 4 hk)
            have hk_ge : 2 ≤ k := hge k hk_mem
            have hk_ne4 : k ≠ 4 := fun hEq => h4' (hEq ▸ hk)
            have hk_odd : k % 2 = 1 := by
              by_contra hnot
              have : k % 2 = 0 := by omega
              exact hk_ne4 (hev k hk_mem this)
            exact ⟨by omega, hk_odd⟩
          match rest with
          | [] => exact hasGDL_perm hperm.symm hasGDL_four
          | [a] =>
            have ha := hodd a (by simp)
            have heq : 2 * (a / 2) + 1 = a := by omega
            have hgoal : HasGDL [4, a] := by
              rw [← heq]; exact hasGDL_four_odd (a / 2) (by omega)
            exact hasGDL_perm hperm.symm hgoal
          | a :: b :: tail =>
            exact hasGDL_perm hperm.symm (h2 (a :: b :: tail) (by simp) hodd)
      · have hodd : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1 := by
          intro k hk
          have hk_ge : 2 ≤ k := hge k hk
          have hk_ne4 : k ≠ 4 := fun hEq => h4 (hEq ▸ hk)
          have hk_odd : k % 2 = 1 := by
            by_contra hnot
            have : k % 2 = 0 := by omega
            exact hk_ne4 (hev k hk this)
          exact ⟨by omega, hk_odd⟩
        match ks with
        | [] => exact hasGDL_nil
        | [a] =>
          have ha := hodd a (by simp)
          have hne3 : a ≠ 3 := by
            intro h3; subst h3
            exact hne (Or.inl rfl)
          exact hasGDL_single a (by omega) hne3
        | [a, b] =>
          have ha := hodd a (by simp)
          have hb := hodd b (by simp)
          have hea : 2 * (a / 2) + 1 = a := by omega
          have heb : 2 * (b / 2) + 1 = b := by omega
          rw [← hea, ← heb]
          exact hasGDL_odd_odd (a / 2) (b / 2) (by omega) (by omega)
        | a :: b :: c :: tail =>
          exact h1 (a :: b :: c :: tail) (by simp) hodd

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_11300.main := by
  intro h1 h2 ks hge
  constructor
  · intro hgdl hbad
    rcases hbad with h3 | h23
    · exact not_hasGDL_three (hasGDL_perm (multiset_eq_singleton_iff_perm.mp h3) hgdl)
    · exact not_hasGDL_two_three (hasGDL_perm (multiset_eq_pair_iff_perm.mp h23) hgdl)
  · intro hne
    exact reduce_backward h1 h2 ks.length ks rfl hge hne

end

end OMA.R_arxiv_1908_11300_R1
