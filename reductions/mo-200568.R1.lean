import OMAStatements.S_mo_200568

/-!
A finite composition fixed set has an odd number of crossings. Baxter's
crossing theorem gives a parity-preserving permutation of their ranks.
The first hypothesis asks for this classical result in the coordinates of
the published statement. See W. M. Boyce, Houston Journal of Mathematics
7 (1981), Theorem 2 and Corollary 2A. https://oeis.org/A001181/a001181_4.pdf

Without a common fixed point the permutation is a derangement. The finite
enumeration below finds two words on five ranks, two on seven and eighteen
on nine. The interval-image proofs exclude both seven-rank words (Boyce,
Theorem 4) and four nine-rank words. The other two hypotheses concern the
five- and nine-rank words that survive. Weak displacement signs allow
additional touching fixed points between the marked crossings.

The original question is Jeff Norden's. https://mathoverflow.net/questions/200568
-/

namespace OMA.R_mo_200568_R1

open Set

/-- Baxter's crossing-point theorem for a finite fixed set. The odd ranks are
down-crossings. The last condition is Baxter and Joichi's between-ranks rule.
The inverse permutation sends rank i to one plus its zero-based list index. -/
def H1 : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) → (OMA.S_mo_200568.fixComp f g).Finite →
    ∃ (m : ℕ) (x : ℕ → ℝ) (p : ℕ → ℕ),
      let n := 2*m+1
      let word := (List.range' 1 n).map p
      StrictMono x ∧ n ≤ (OMA.S_mo_200568.fixComp f g).ncard ∧ Set.InjOn p (Icc 1 n) ∧
      (∀ i, 1 ≤ i → i ≤ n → x i ∈ Icc (0:ℝ) 1 ∧ 1 ≤ p i ∧ p i ≤ n ∧
        p i % 2 = i % 2 ∧ f (x i) = x (p i) ∧ g (x i) = x (word.idxOf i + 1) ∧
        f (g (x i)) = x i) ∧
      (∀ i, 1 ≤ i → i < n → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) ∧
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) ∧ (∀ t ∈ Icc (x n) 1, f (g t) ≤ t) ∧
      (∀ i j, 1 ≤ i → i < n → 1 ≤ j → j ≤ n →
        min (p i) (p (i+1)) < p j → p j < max (p i) (p (i+1)) →
        if i % 2 = 0 then i+1 < j else j < i)

/-- Five crossings, with the two orientations of the action (135)(24). -/
def H2 : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) → (OMA.S_mo_200568.fixComp f g).Finite →
    (OMA.S_mo_200568.fixComp f g).ncard ≤ 10 →
    ∀ word ∈ ([[3, 4, 5, 2, 1], [5, 4, 1, 2, 3]] : List (List ℕ)), ∀ x : ℕ → ℝ, StrictMono x →
      (∀ j, 1 ≤ j → j ≤ 5 → x j ∈ Icc (0:ℝ) 1 ∧
        f (x j) = x (word.getD (j-1) 0) ∧ g (x j) = x (word.idxOf j + 1)) →
      (∀ i, 1 ≤ i → i < 5 → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) →
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) → (∀ t ∈ Icc (x 5) 1, f (g t) ≤ t) →
      ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t

/-- The fourteen remaining nine-crossing words, including their inverse orientations. -/
def H3 : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) → (OMA.S_mo_200568.fixComp f g).Finite →
    (OMA.S_mo_200568.fixComp f g).ncard ≤ 10 →
    ∀ word ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1],
      [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1],
      [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1],
      [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3],
      [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1],
      [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3],
      [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1]] : List (List ℕ)), ∀ x : ℕ → ℝ, StrictMono x →
      (∀ j, 1 ≤ j → j ≤ 9 → x j ∈ Icc (0:ℝ) 1 ∧
        f (x j) = x (word.getD (j-1) 0) ∧ g (x j) = x (word.idxOf j + 1)) →
      (∀ i, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) →
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) → (∀ t ∈ Icc (x 9) 1, f (g t) ≤ t) →
      ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t


theorem mem_consecutive_gap {x : ℕ → ℝ} {y : ℝ} {l r : ℕ}
    (hlr : l < r) (hy : y ∈ Icc (x l) (x r)) :
    ∃ j, l ≤ j ∧ j < r ∧ y ∈ Icc (x j) (x (j+1)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : l < r
    · by_cases h' : y ≤ x r
      · obtain ⟨j, hj, hj', hjy⟩ := ih h ⟨hy.1, h'⟩
        exact ⟨j, hj, by omega, hjy⟩
      · exact ⟨r, h.le, by omega, le_of_not_ge h', hy.2⟩
    · have e : l = r := by omega
      exact ⟨r, by omega, by omega, e ▸ hy⟩

/-- An image of a gap containing two values contains every value between them. -/
private theorem fills {u : ℝ → ℝ} {l r a b : ℝ}
    (hu : ContinuousOn u (Icc l r)) (ha : a ∈ u '' Icc l r) (hb : b ∈ u '' Icc l r) :
    Icc a b ⊆ u '' Icc l r := by
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨z, hz, rfl⟩ := hb
  exact isPreconnected_Icc.intermediate_value ht hz hu

/-- R a i j means that map a reaches landmark j on gap i.
Maps 0 and 1 are the two factors and 2 is their common composition. -/
theorem image_rules (n : ℕ) (P Q : List ℕ) (f g : ℝ → ℝ) (x : ℕ → ℝ)
    (xs : StrictMono x) (unit : ∀ j, 1 ≤ j → j ≤ n → x j ∈ Icc (0:ℝ) 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fp : ∀ j, 1 ≤ j → j ≤ n → f (x j) = x (P.getD (j-1) 0))
    (gp : ∀ j, 1 ≤ j → j ≤ n → g (x j) = x (Q.getD (j-1) 0))
    (signs : ∀ i, 1 ≤ i → i < n → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) :
    ∃ R : ℕ → ℕ → ℕ → Prop,
      (∀ a i j, a < 2 → 1 ≤ i → i < n → (j = i ∨ j = i+1) →
        R a i ((if a=0 then P else Q).getD (j-1) 0)) ∧
      (∀ a i l k r, a < 2 → 1 ≤ i → i < n → l ≤ k → k ≤ r →
        R a i l → R a i r → R a i k) ∧
      (∀ i k, 1 ≤ i → i < n → ((i % 2 = 0 ∧ k < i) ∨ (i % 2 = 1 ∧ i+1 < k)) →
        ¬ R 2 i k) ∧
      (∀ a i j, a < 2 → 1 ≤ i → i < n → 1 ≤ j → j ≤ n →
        R a i j → R 2 i ((if a=0 then Q else P).getD (j-1) 0)) ∧
      (∀ a i j k, a < 2 → 1 ≤ i → i < n →
        R a i j → R a i (j+1) → R (1-a) j k → R 2 i k) ∧
      (∀ a i k l r e, a < 2 → 1 ≤ i → i < n → l < e → e < r →
        R a i e → ¬ R a i l → ¬ R a i r →
        (∀ j, l ≤ j → j < r → ¬ R (1-a) j k) → ¬ R 2 i k) := by
  let gap (i : ℕ) := Icc (x i) (x (i+1))
  let u (a : ℕ) : ℝ → ℝ := if a = 0 then f else if a = 1 then g else fun t => f (g t)
  let R (a i j : ℕ) := x j ∈ u a '' gap i
  have sub (i : ℕ) (hi : 1 ≤ i) (hn : i < n) : gap i ⊆ Icc 0 1 :=
    Icc_subset_Icc (unit i hi (by omega)).1 (unit (i+1) (by omega) (by omega)).2
  have cont (a i : ℕ) (ha : a < 2) (hi : 1 ≤ i) (hn : i < n) :
      ContinuousOn (u a) (gap i) := by
    interval_cases a
    · exact cf.mono (sub i hi hn)
    · exact cg.mono (sub i hi hn)
  have act (a j : ℕ) (ha : a < 2) (hj : 1 ≤ j) (hn : j ≤ n) :
      u a (x j) = x ((if a=0 then P else Q).getD (j-1) 0) := by
    interval_cases a
    · exact fp j hj hn
    · exact gp j hj hn
  have swap (a i : ℕ) (ha : a < 2) (hi : 1 ≤ i) (hn : i < n) {t} (ht : t ∈ gap i) :
      u (1-a) (u a t) = u 2 t := by
    interval_cases a
    · exact (comm t (sub i hi hn ht)).symm
    · rfl
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i j ha hi hn hj
    have h : x j ∈ gap i := by
      rcases hj with rfl | rfl
      · exact left_mem_Icc.mpr (xs.monotone (by omega))
      · exact right_mem_Icc.mpr (xs.monotone (by omega))
    exact ⟨x j, h, act a j ha (by omega) (by omega)⟩
  · intro a i l k r ha hi hn hl hr hL hR
    exact fills (cont a i ha hi hn) hL hR ⟨xs.monotone hl,xs.monotone hr⟩
  · rintro i k hi hn hk ⟨t, ht, he⟩
    change f (g t) = x k at he
    have hs := signs i hi hn t ht
    rcases hk with ⟨hm,hlt⟩ | ⟨hm,hlt⟩
    · rw [if_pos hm, he] at hs
      exact (xs hlt).not_ge (ht.1.trans hs)
    · rw [if_neg (by omega : ¬ i % 2 = 0), he] at hs
      exact (xs hlt).not_ge (hs.trans ht.2)
  · rintro a i j ha hi hn hj hjn ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    rw [← swap a i ha hi hn ht, he]
    interval_cases a
    · exact gp j hj hjn
    · exact fp j hj hjn
  · intro a i j k ha hi hn hL hR hz
    obtain ⟨y, hy, he⟩ := hz
    obtain ⟨t, ht, ht'⟩ := fills (cont a i ha hi hn) hL hR hy
    exact ⟨t, ht, (swap a i ha hi hn ht).symm.trans ((congrArg (u (1-a)) ht').trans he)⟩
  · intro a i k l r e ha hi hn hl hr he hL hR hmiss hhit
    obtain ⟨t, ht, ht'⟩ := hhit
    have hy : u a t ∈ u a '' gap i := ⟨t, ht, rfl⟩
    have left : x l ≤ u a t := by
      by_contra! hc
      exact hL (fills (cont a i ha hi hn) hy he ⟨hc.le,(xs hl).le⟩)
    have right : u a t ≤ x r := by
      by_contra! hc
      exact hR (fills (cont a i ha hi hn) he hy ⟨(xs hr).le,hc.le⟩)
    obtain ⟨j, hj, hj', hjy⟩ := mem_consecutive_gap (hl.trans hr) ⟨left,right⟩
    exact hmiss j hj hj' ⟨u a t, hjy, (swap a i ha hi hn ht).trans ht'⟩

theorem seven_crossing_obstruction (f g : ℝ → ℝ) (x : ℕ → ℝ)
    (xs : StrictMono x) (unit : ∀ j, 1 ≤ j → j ≤ 7 → x j ∈ Icc (0:ℝ) 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fp : ∀ j, 1 ≤ j → j ≤ 7 → f (x j) = x (([7, 6, 1, 2, 3, 4, 5] : List ℕ).getD (j-1) 0))
    (gp : ∀ j, 1 ≤ j → j ≤ 7 → g (x j) = x (([3, 4, 5, 6, 7, 2, 1] : List ℕ).getD (j-1) 0))
    (sg : ∀ i, 1 ≤ i → i < 7 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) : False := by
  obtain ⟨R, endpoint, span, forbidden, compose, cover, escape⟩ :=
    image_rules 7 [7, 6, 1, 2, 3, 4, 5] [3, 4, 5, 6, 7, 2, 1] f g x xs unit cf cg comm fp gp sg
  have hitsG5at2 : R 1 5 2 := endpoint 1 5 6 (by decide) (by decide) (by decide) (by decide)
  have hitsG5at7 : R 1 5 7 := endpoint 1 5 5 (by decide) (by decide) (by decide) (by decide)
  have hitsG5at3 : R 1 5 3 := span 1 5 2 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) hitsG5at2 hitsG5at7
  have hitsF2at1 : R 0 2 1 := endpoint 0 2 3 (by decide) (by decide) (by decide) (by decide)
  have hitsH5at1 : R 2 5 1 := cover 1 5 2 1 (by decide) (by decide) (by decide) hitsG5at2 hitsG5at3 hitsF2at1
  have hitsG3at5 : R 1 3 5 := endpoint 1 3 3 (by decide) (by decide) (by decide) (by decide)
  have hitsG3at6 : R 1 3 6 := endpoint 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have noH3at5 : ¬ R 2 3 5 := forbidden 3 5 (by decide) (by decide) (by decide)
  have noF5at5 : ¬ R 0 5 5 := fun ht => noH3at5 (cover 1 3 5 5 (by decide) (by decide) (by decide) hitsG3at5 hitsG3at6 ht)
  have noH1at7 : ¬ R 2 1 7 := forbidden 1 7 (by decide) (by decide) (by decide)
  have noG1at1 : ¬ R 1 1 1 := fun ht => noH1at7 (compose 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF4at2 : R 0 4 2 := endpoint 0 4 4 (by decide) (by decide) (by decide) (by decide)
  have hitsF4at3 : R 0 4 3 := endpoint 0 4 5 (by decide) (by decide) (by decide) (by decide)
  have noH4at1 : ¬ R 2 4 1 := forbidden 4 1 (by decide) (by decide) (by decide)
  have noG2at1 : ¬ R 1 2 1 := fun ht => noH4at1 (cover 0 4 2 1 (by decide) (by decide) (by decide) hitsF4at2 hitsF4at3 ht)
  have noH3at7 : ¬ R 2 3 7 := forbidden 3 7 (by decide) (by decide) (by decide)
  have noG3at1 : ¬ R 1 3 1 := fun ht => noH3at7 (compose 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF6at4 : R 0 6 4 := endpoint 0 6 6 (by decide) (by decide) (by decide) (by decide)
  have hitsF6at5 : R 0 6 5 := endpoint 0 6 7 (by decide) (by decide) (by decide) (by decide)
  have noH6at1 : ¬ R 2 6 1 := forbidden 6 1 (by decide) (by decide) (by decide)
  have noG4at1 : ¬ R 1 4 1 := fun ht => noH6at1 (cover 0 6 4 1 (by decide) (by decide) (by decide) hitsF6at4 hitsF6at5 ht)
  have hitsF5at1 : R 0 5 1 := by
    by_contra miss
    apply escape 0 5 1 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 0 5 5 (by decide) (by decide) (by decide) (by decide)) miss noF5at5 _ hitsH5at1
    intro j jl jr
    interval_cases j <;> assumption
  have hitsG2at5 : R 1 2 5 := endpoint 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have hitsF2at6 : R 0 2 6 := endpoint 0 2 2 (by decide) (by decide) (by decide) (by decide)
  have hitsF2at3 : R 0 2 3 := span 0 2 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF2at1 hitsF2at6
  have hitsF2at4 : R 0 2 4 := span 0 2 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF2at1 hitsF2at6
  have hitsH2at6 : R 2 2 6 := cover 0 2 3 6 (by decide) (by decide) (by decide) hitsF2at3 hitsF2at4 hitsG3at6
  have noH2at1 : ¬ R 2 2 1 := forbidden 2 1 (by decide) (by decide) (by decide)
  have noG2at3 : ¬ R 1 2 3 := fun ht => noH2at1 (compose 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG1at3 : R 1 1 3 := endpoint 1 1 1 (by decide) (by decide) (by decide) (by decide)
  have hitsG1at4 : R 1 1 4 := endpoint 1 1 2 (by decide) (by decide) (by decide) (by decide)
  have noH1at6 : ¬ R 2 1 6 := forbidden 1 6 (by decide) (by decide) (by decide)
  have noF3at6 : ¬ R 0 3 6 := fun ht => noH1at6 (cover 1 1 3 6 (by decide) (by decide) (by decide) hitsG1at3 hitsG1at4 ht)
  have noH4at2 : ¬ R 2 4 2 := forbidden 4 2 (by decide) (by decide) (by decide)
  have noF4at6 : ¬ R 0 4 6 := fun ht => noH4at2 (compose 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have noH3at6 : ¬ R 2 3 6 := forbidden 3 6 (by decide) (by decide) (by decide)
  have noF5at6 : ¬ R 0 5 6 := fun ht => noH3at6 (cover 1 3 5 6 (by decide) (by decide) (by decide) hitsG3at5 hitsG3at6 ht)
  have hitsG2at6 : R 1 2 6 := by
    by_contra miss
    apply escape 1 2 6 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 1 2 2 (by decide) (by decide) (by decide) (by decide)) noG2at3 miss _ hitsH2at6
    intro j jl jr
    interval_cases j <;> assumption
  have noF5at1 : ¬ R 0 5 1 := fun ht => noH2at1 (cover 1 2 5 1 (by decide) (by decide) (by decide) hitsG2at5 hitsG2at6 ht)
  exact noF5at1 hitsF5at1

theorem nine_shift_obstruction (f g : ℝ → ℝ) (x : ℕ → ℝ)
    (xs : StrictMono x) (unit : ∀ j, 1 ≤ j → j ≤ 9 → x j ∈ Icc (0:ℝ) 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fp : ∀ j, 1 ≤ j → j ≤ 9 → f (x j) = x (([3, 4, 5, 6, 7, 8, 9, 2, 1] : List ℕ).getD (j-1) 0))
    (gp : ∀ j, 1 ≤ j → j ≤ 9 → g (x j) = x (([9, 8, 1, 2, 3, 4, 5, 6, 7] : List ℕ).getD (j-1) 0))
    (sg : ∀ i, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) : False := by
  obtain ⟨R, endpoint, span, forbidden, compose, cover, escape⟩ :=
    image_rules 9 [3, 4, 5, 6, 7, 8, 9, 2, 1] [9, 8, 1, 2, 3, 4, 5, 6, 7] f g x xs unit cf cg comm fp gp sg
  have hitsG2at1 : R 1 2 1 := endpoint 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have hitsG2at8 : R 1 2 8 := endpoint 1 2 2 (by decide) (by decide) (by decide) (by decide)
  have hitsG2at5 : R 1 2 5 := span 1 2 1 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) hitsG2at1 hitsG2at8
  have hitsG2at6 : R 1 2 6 := span 1 2 1 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) hitsG2at1 hitsG2at8
  have hitsF5at8 : R 0 5 8 := endpoint 0 5 6 (by decide) (by decide) (by decide) (by decide)
  have hitsH2at8 : R 2 2 8 := cover 1 2 5 8 (by decide) (by decide) (by decide) hitsG2at5 hitsG2at6 hitsF5at8
  have noH2at1 : ¬ R 2 2 1 := forbidden 2 1 (by decide) (by decide) (by decide)
  have noF2at3 : ¬ R 0 2 3 := fun ht => noH2at1 (compose 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF1at3 : R 0 1 3 := endpoint 0 1 1 (by decide) (by decide) (by decide) (by decide)
  have hitsF1at4 : R 0 1 4 := endpoint 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have noH1at8 : ¬ R 2 1 8 := forbidden 1 8 (by decide) (by decide) (by decide)
  have noG3at8 : ¬ R 1 3 8 := fun ht => noH1at8 (cover 0 1 3 8 (by decide) (by decide) (by decide) hitsF1at3 hitsF1at4 ht)
  have noH4at2 : ¬ R 2 4 2 := forbidden 4 2 (by decide) (by decide) (by decide)
  have noG4at8 : ¬ R 1 4 8 := fun ht => noH4at2 (compose 1 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF3at5 : R 0 3 5 := endpoint 0 3 3 (by decide) (by decide) (by decide) (by decide)
  have hitsF3at6 : R 0 3 6 := endpoint 0 3 4 (by decide) (by decide) (by decide) (by decide)
  have noH3at8 : ¬ R 2 3 8 := forbidden 3 8 (by decide) (by decide) (by decide)
  have noG5at8 : ¬ R 1 5 8 := fun ht => noH3at8 (cover 0 3 5 8 (by decide) (by decide) (by decide) hitsF3at5 hitsF3at6 ht)
  have noH6at2 : ¬ R 2 6 2 := forbidden 6 2 (by decide) (by decide) (by decide)
  have noG6at8 : ¬ R 1 6 8 := fun ht => noH6at2 (compose 1 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF5at7 : R 0 5 7 := endpoint 0 5 5 (by decide) (by decide) (by decide) (by decide)
  have noH5at8 : ¬ R 2 5 8 := forbidden 5 8 (by decide) (by decide) (by decide)
  have noG7at8 : ¬ R 1 7 8 := fun ht => noH5at8 (cover 0 5 7 8 (by decide) (by decide) (by decide) hitsF5at7 hitsF5at8 ht)
  have hitsG8at7 : R 1 8 7 := endpoint 1 8 9 (by decide) (by decide) (by decide) (by decide)
  have hitsF7at2 : R 0 7 2 := endpoint 0 7 8 (by decide) (by decide) (by decide) (by decide)
  have noH8at2 : ¬ R 2 8 2 := forbidden 8 2 (by decide) (by decide) (by decide)
  have noG8at8 : ¬ R 1 8 8 := fun ht => noH8at2 (cover 1 8 7 2 (by decide) (by decide) (by decide) hitsG8at7 ht hitsF7at2)
  have hitsF2at9 : R 0 2 9 := by
    by_contra miss
    apply escape 0 2 8 3 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 0 2 2 (by decide) (by decide) (by decide) (by decide)) noF2at3 miss _ hitsH2at8
    intro j jl jr
    interval_cases j <;> assumption
  have hitsF7at9 : R 0 7 9 := endpoint 0 7 7 (by decide) (by decide) (by decide) (by decide)
  have hitsF7at3 : R 0 7 3 := span 0 7 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF7at2 hitsF7at9
  have hitsH7at1 : R 2 7 1 := cover 0 7 2 1 (by decide) (by decide) (by decide) hitsF7at2 hitsF7at3 hitsG2at1
  have noH5at7 : ¬ R 2 5 7 := forbidden 5 7 (by decide) (by decide) (by decide)
  have noG7at7 : ¬ R 1 7 7 := fun ht => noH5at7 (cover 0 5 7 7 (by decide) (by decide) (by decide) hitsF5at7 hitsF5at8 ht)
  have hitsG4at2 : R 1 4 2 := endpoint 1 4 4 (by decide) (by decide) (by decide) (by decide)
  have hitsG4at3 : R 1 4 3 := endpoint 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have noH4at1 : ¬ R 2 4 1 := forbidden 4 1 (by decide) (by decide) (by decide)
  have noF2at1 : ¬ R 0 2 1 := fun ht => noH4at1 (cover 1 4 2 1 (by decide) (by decide) (by decide) hitsG4at2 hitsG4at3 ht)
  have noH3at9 : ¬ R 2 3 9 := forbidden 3 9 (by decide) (by decide) (by decide)
  have noF3at1 : ¬ R 0 3 1 := fun ht => noH3at9 (compose 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG6at4 : R 1 6 4 := endpoint 1 6 6 (by decide) (by decide) (by decide) (by decide)
  have hitsG6at5 : R 1 6 5 := endpoint 1 6 7 (by decide) (by decide) (by decide) (by decide)
  have noH6at1 : ¬ R 2 6 1 := forbidden 6 1 (by decide) (by decide) (by decide)
  have noF4at1 : ¬ R 0 4 1 := fun ht => noH6at1 (cover 1 6 4 1 (by decide) (by decide) (by decide) hitsG6at4 hitsG6at5 ht)
  have noH5at9 : ¬ R 2 5 9 := forbidden 5 9 (by decide) (by decide) (by decide)
  have noF5at1 : ¬ R 0 5 1 := fun ht => noH5at9 (compose 0 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG8at6 : R 1 8 6 := endpoint 1 8 8 (by decide) (by decide) (by decide) (by decide)
  have noH8at1 : ¬ R 2 8 1 := forbidden 8 1 (by decide) (by decide) (by decide)
  have noF6at1 : ¬ R 0 6 1 := fun ht => noH8at1 (cover 1 8 6 1 (by decide) (by decide) (by decide) hitsG8at6 hitsG8at7 ht)
  have hitsG7at2 : R 1 7 2 := by
    by_contra miss
    apply escape 1 7 1 2 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 1 7 7 (by decide) (by decide) (by decide) (by decide)) miss noG7at7 _ hitsH7at1
    intro j jl jr
    interval_cases j <;> assumption
  have hitsG7at3 : R 1 7 3 := by
    by_contra miss
    apply escape 1 7 1 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 1 7 7 (by decide) (by decide) (by decide) (by decide)) miss noG7at7 _ hitsH7at1
    intro j jl jr
    interval_cases j <;> assumption
  have noH7at9 : ¬ R 2 7 9 := forbidden 7 9 (by decide) (by decide) (by decide)
  have noF2at9 : ¬ R 0 2 9 := fun ht => noH7at9 (cover 1 7 2 9 (by decide) (by decide) (by decide) hitsG7at2 hitsG7at3 ht)
  exact noF2at9 hitsF2at9

theorem nine_middle_obstruction (f g : ℝ → ℝ) (x : ℕ → ℝ)
    (xs : StrictMono x) (unit : ∀ j, 1 ≤ j → j ≤ 9 → x j ∈ Icc (0:ℝ) 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fp : ∀ j, 1 ≤ j → j ≤ 9 → f (x j) = x (([7, 8, 9, 6, 3, 4, 5, 2, 1] : List ℕ).getD (j-1) 0))
    (gp : ∀ j, 1 ≤ j → j ≤ 9 → g (x j) = x (([9, 8, 5, 6, 7, 4, 1, 2, 3] : List ℕ).getD (j-1) 0))
    (sg : ∀ i, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) : False := by
  obtain ⟨R, endpoint, span, forbidden, compose, cover, escape⟩ :=
    image_rules 9 [7, 8, 9, 6, 3, 4, 5, 2, 1] [9, 8, 5, 6, 7, 4, 1, 2, 3] f g x xs unit cf cg comm fp gp sg
  have hitsG5at4 : R 1 5 4 := endpoint 1 5 6 (by decide) (by decide) (by decide) (by decide)
  have hitsG5at7 : R 1 5 7 := endpoint 1 5 5 (by decide) (by decide) (by decide) (by decide)
  have hitsG5at5 : R 1 5 5 := span 1 5 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) hitsG5at4 hitsG5at7
  have hitsF4at3 : R 0 4 3 := endpoint 0 4 5 (by decide) (by decide) (by decide) (by decide)
  have hitsF4at6 : R 0 4 6 := endpoint 0 4 4 (by decide) (by decide) (by decide) (by decide)
  have hitsF4at4 : R 0 4 4 := span 0 4 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF4at3 hitsF4at6
  have hitsH5at4 : R 2 5 4 := cover 1 5 4 4 (by decide) (by decide) (by decide) hitsG5at4 hitsG5at5 hitsF4at4
  have noH5at9 : ¬ R 2 5 9 := forbidden 5 9 (by decide) (by decide) (by decide)
  have noF5at1 : ¬ R 0 5 1 := fun ht => noH5at9 (compose 0 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG3at5 : R 1 3 5 := endpoint 1 3 3 (by decide) (by decide) (by decide) (by decide)
  have hitsG3at6 : R 1 3 6 := endpoint 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have noH3at5 : ¬ R 2 3 5 := forbidden 3 5 (by decide) (by decide) (by decide)
  have noF5at5 : ¬ R 0 5 5 := fun ht => noH3at5 (cover 1 3 5 5 (by decide) (by decide) (by decide) hitsG3at5 hitsG3at6 ht)
  have noH1at6 : ¬ R 2 1 6 := forbidden 1 6 (by decide) (by decide) (by decide)
  have noG1at4 : ¬ R 1 1 4 := fun ht => noH1at6 (compose 1 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have noH3at6 : ¬ R 2 3 6 := forbidden 3 6 (by decide) (by decide) (by decide)
  have noG3at4 : ¬ R 1 3 4 := fun ht => noH3at6 (compose 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF6at4 : R 0 6 4 := endpoint 0 6 6 (by decide) (by decide) (by decide) (by decide)
  have hitsF6at5 : R 0 6 5 := endpoint 0 6 7 (by decide) (by decide) (by decide) (by decide)
  have noH6at4 : ¬ R 2 6 4 := forbidden 6 4 (by decide) (by decide) (by decide)
  have noG4at4 : ¬ R 1 4 4 := fun ht => noH6at4 (cover 0 6 4 4 (by decide) (by decide) (by decide) hitsF6at4 hitsF6at5 ht)
  have hitsG2at4 : R 1 2 4 := by
    by_contra miss
    apply escape 0 5 4 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 0 5 5 (by decide) (by decide) (by decide) (by decide)) noF5at1 noF5at5 _ hitsH5at4
    intro j jl jr
    interval_cases j <;> assumption
  have hitsG2at5 : R 1 2 5 := endpoint 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have hitsF3at6 : R 0 3 6 := endpoint 0 3 4 (by decide) (by decide) (by decide) (by decide)
  have hitsF3at9 : R 0 3 9 := endpoint 0 3 3 (by decide) (by decide) (by decide) (by decide)
  have hitsF3at7 : R 0 3 7 := span 0 3 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF3at6 hitsF3at9
  have hitsG6at1 : R 1 6 1 := endpoint 1 6 7 (by decide) (by decide) (by decide) (by decide)
  have hitsH3at1 : R 2 3 1 := cover 0 3 6 1 (by decide) (by decide) (by decide) hitsF3at6 hitsF3at7 hitsG6at1
  have noH3at7 : ¬ R 2 3 7 := forbidden 3 7 (by decide) (by decide) (by decide)
  have noG3at1 : ¬ R 1 3 1 := fun ht => noH3at7 (compose 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have noG3at7 : ¬ R 1 3 7 := fun ht => noH3at5 (cover 1 3 6 5 (by decide) (by decide) (by decide) hitsG3at6 ht hitsF6at5)
  have noH1at9 : ¬ R 2 1 9 := forbidden 1 9 (by decide) (by decide) (by decide)
  have noF1at1 : ¬ R 0 1 1 := fun ht => noH1at9 (compose 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG8at2 : R 1 8 2 := endpoint 1 8 8 (by decide) (by decide) (by decide) (by decide)
  have hitsG8at3 : R 1 8 3 := endpoint 1 8 9 (by decide) (by decide) (by decide) (by decide)
  have noH8at1 : ¬ R 2 8 1 := forbidden 8 1 (by decide) (by decide) (by decide)
  have noF2at1 : ¬ R 0 2 1 := fun ht => noH8at1 (cover 1 8 2 1 (by decide) (by decide) (by decide) hitsG8at2 hitsG8at3 ht)
  have noH3at9 : ¬ R 2 3 9 := forbidden 3 9 (by decide) (by decide) (by decide)
  have noF3at1 : ¬ R 0 3 1 := fun ht => noH3at9 (compose 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG4at6 : R 1 4 6 := endpoint 1 4 4 (by decide) (by decide) (by decide) (by decide)
  have hitsG4at7 : R 1 4 7 := endpoint 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have noH4at1 : ¬ R 2 4 1 := forbidden 4 1 (by decide) (by decide) (by decide)
  have noF6at1 : ¬ R 0 6 1 := fun ht => noH4at1 (cover 1 4 6 1 (by decide) (by decide) (by decide) hitsG4at6 hitsG4at7 ht)
  have hitsF4at1 : R 0 4 1 := by
    by_contra miss
    apply escape 1 3 1 1 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 1 3 3 (by decide) (by decide) (by decide) (by decide)) noG3at1 noG3at7 _ hitsH3at1
    intro j jl jr
    interval_cases j <;> assumption
  have noH2at1 : ¬ R 2 2 1 := forbidden 2 1 (by decide) (by decide) (by decide)
  have noG2at4 : ¬ R 1 2 4 := fun ht => noH2at1 (cover 1 2 4 1 (by decide) (by decide) (by decide) ht hitsG2at5 hitsF4at1)
  exact noG2at4 hitsG2at4

private theorem in_ranks {n j : ℕ} : j ∈ List.range' 1 n ↔ 1 ≤ j ∧ j ≤ n := by
  simp only [List.mem_range', one_mul]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨j-1, by omega, by omega⟩

private theorem word_at {n : ℕ} (p : ℕ → ℕ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    ((List.range' 1 n).map p).getD (j-1) 0 = p j := by
  have h : j-1 < ((List.range' 1 n).map p).length := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, show 1+(j-1)=j by omega]

/-- Build the candidate permutations one position at a time, omitting used ranks. -/
private theorem in_candidates (n : ℕ) (is : List ℕ) (p : ℕ → ℕ)
    (bounds : ∀ i ∈ is, p i ∈ List.range' 1 n ∧ p i % 2 = i % 2 ∧ p i ≠ i)
    (nd : (is.map p).Nodup) :
    is.map p ∈ is.foldr (fun i tails => tails.flatMap fun tail =>
      (((List.range' 1 n).filter fun k => decide (k%2 = i%2 ∧ k ≠ i ∧ k ∉ tail)).map
        fun k => k :: tail)) [[]] := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hi, hp, hn⟩ := bounds i (by simp)
    rw [List.map_cons, List.nodup_cons] at nd
    simp only [List.foldr_cons, List.map_cons, List.mem_flatMap, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    exact ⟨is.map p, ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) nd.2,
      p i, ⟨hi, hp, hn, nd.1⟩, rfl⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
private theorem classify {n : ℕ} (p : ℕ → ℕ) (hn : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9)
    (bounds : ∀ i ∈ List.range' 1 n, p i ∈ List.range' 1 n ∧ p i % 2 = i % 2 ∧ p i ≠ i)
    (nd : ((List.range' 1 n).map p).Nodup)
    (between : ∀ i j, 1 ≤ i → i < n → 1 ≤ j → j ≤ n →
      min (p i) (p (i+1)) < p j → p j < max (p i) (p (i+1)) →
      if i % 2 = 0 then i+1 < j else j < i) :
    (n = 5 ∧ ((List.range' 1 n).map p) ∈ ([[3, 4, 5, 2, 1], [5, 4, 1, 2, 3]] : List (List ℕ))) ∨
      (n = 7 ∧ ((List.range' 1 n).map p) ∈ ([[7, 6, 1, 2, 3, 4, 5], [3, 4, 5, 6, 7, 2, 1]] : List (List ℕ))) ∨
      (n = 9 ∧ ((List.range' 1 n).map p) ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1], [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1], [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1], [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3], [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1], [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3], [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1], [3, 4, 5, 6, 7, 8, 9, 2, 1], [9, 8, 1, 2, 3, 4, 5, 6, 7], [7, 8, 9, 6, 3, 4, 5, 2, 1], [9, 8, 5, 6, 7, 4, 1, 2, 3]] : List (List ℕ))) := by
  let opt (k : ℕ) := (List.range' 1 k).foldr (fun i (tails : List (List ℕ)) =>
    tails.flatMap fun tail => (((List.range' 1 k).filter fun v =>
      decide (v%2 = i%2 ∧ v ≠ i ∧ v ∉ tail)).map fun v => v :: tail)) [[]]
  let good (k : ℕ) (w : List ℕ) := (List.range' 1 (k-1)).all fun i =>
    (List.range' 1 k).all fun j =>
      let a := w.getD (i-1) 0
      let b := w.getD (i+1-1) 0
      let c := w.getD (j-1) 0
      decide (min a b < c → c < max a b → if i%2 = 0 then i+1 < j else j < i)
  let w := (List.range' 1 n).map p
  have hw : w ∈ opt n := in_candidates n _ p bounds nd
  have hg : good n w = true := by
    dsimp only [good]
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro i hi j hj
    obtain ⟨hi1, hi2⟩ := in_ranks.mp hi
    obtain ⟨hj1, hj2⟩ := in_ranks.mp hj
    have hin : i < n := by omega
    simpa only [w, word_at p i hi1 hin.le, word_at (n := n) p (i+1) (by omega) (by omega),
      word_at p j hj1 hj2] using between i j hi1 hin hj1 hj2
  have valid : w ∈ (opt n).filter (good n) := List.mem_filter.mpr ⟨hw,hg⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · have verified : ((opt 1).filter (good 1)).all (fun a => a ∈ ([] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    simp at found
  · have verified : ((opt 3).filter (good 3)).all (fun a => a ∈ ([] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    simp at found
  · have verified : ((opt 5).filter (good 5)).all (fun a => a ∈ ([[3, 4, 5, 2, 1], [5, 4, 1, 2, 3]] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    exact Or.inl ⟨rfl, of_decide_eq_true found⟩
  · have verified : ((opt 7).filter (good 7)).all (fun a => a ∈ ([[7, 6, 1, 2, 3, 4, 5], [3, 4, 5, 6, 7, 2, 1]] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    exact Or.inr (Or.inl ⟨rfl, of_decide_eq_true found⟩)
  · have verified : ((opt 9).filter (good 9)).all (fun a => a ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1], [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1], [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1], [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3], [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1], [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3], [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1], [3, 4, 5, 6, 7, 8, 9, 2, 1], [9, 8, 1, 2, 3, 4, 5, 6, 7], [7, 8, 9, 6, 3, 4, 5, 2, 1], [9, 8, 5, 6, 7, 4, 1, 2, 3]] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    exact Or.inr (Or.inr ⟨rfl, of_decide_eq_true found⟩)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_200568.main := by
  intro baxter five nine f g cf cg mf mg comm nc finite
  by_contra! small
  have ten : (OMA.S_mo_200568.fixComp f g).ncard ≤ 10 := by omega
  obtain ⟨m, x, p, xs, cap, inj, data, signs, left, right, between⟩ :=
    baxter f g cf cg mf mg comm finite
  generalize hn : 2*m+1 = n at cap inj data signs right between
  have hn' : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 := by omega
  let w := (List.range' 1 n).map p
  have bounds : ∀ i ∈ List.range' 1 n, p i ∈ List.range' 1 n ∧ p i % 2 = i % 2 ∧ p i ≠ i := by
    intro i hi
    obtain ⟨h1,h2⟩ := in_ranks.mp hi
    obtain ⟨hu,lo,up,par,fe,_,he⟩ := data i h1 h2
    refine ⟨in_ranks.mpr ⟨lo,up⟩, par, ?_⟩
    intro e
    rw [e] at fe
    rw [comm _ hu, fe] at he
    exact nc _ hu ⟨fe,he⟩
  have nd : w.Nodup := List.Nodup.map_on (fun _ hi _ hj eq =>
    inj (in_ranks.mp hi) (in_ranks.mp hj) eq) (List.nodup_range' _)
  have unit (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) := (data j h1 h2).1
  have words (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
      x j ∈ Icc (0:ℝ) 1 ∧ f (x j) = x (w.getD (j-1) 0) ∧ g (x j) = x (w.idxOf j + 1) := by
    obtain ⟨hu, _, _, _, hf, hg, _⟩ := data j h1 h2
    exact ⟨hu, by simpa only [w, word_at p j h1 h2] using hf, hg⟩
  have witnessed (P Q : List ℕ) (hw : w = P)
      (inverse : ∀ j, 1 ≤ j → j ≤ n → P.idxOf j + 1 = Q.getD (j-1) 0) :
      (∀ j, 1 ≤ j → j ≤ n → f (x j) = x (P.getD (j-1) 0)) ∧
      (∀ j, 1 ≤ j → j ≤ n → g (x j) = x (Q.getD (j-1) 0)) := by
    constructor
    · intro j h1 h2
      simpa only [hw] using (words j h1 h2).2.1
    · intro j h1 h2
      simpa only [hw, inverse j h1 h2] using (words j h1 h2).2.2
  have comm' : ∀ t ∈ Icc (0:ℝ) 1, g (f t) = f (g t) := fun t ht => (comm t ht).symm
  have signs' (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) (t : ℝ) (ht : t ∈ Icc (x i) (x (i+1))) :
      if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
    have hu : t ∈ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (unit i h1 h2.le).1 (unit (i+1) (by omega) (by omega)).2 ht
    rw [← comm t hu]
    exact signs i h1 h2 t ht
  have never : ¬ ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
    rintro ⟨t,ht,h⟩
    exact nc t ht h
  rcases classify p hn' bounds nd between with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · exact never (five f g cf cg mf mg comm finite ten w hw x xs words signs left right)
  · change w ∈ ([[7, 6, 1, 2, 3, 4, 5], [3, 4, 5, 6, 7, 2, 1]] : List (List ℕ)) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw
    · obtain ⟨fa,ga⟩ := witnessed [7, 6, 1, 2, 3, 4, 5] [3, 4, 5, 6, 7, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact seven_crossing_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [3, 4, 5, 6, 7, 2, 1] [7, 6, 1, 2, 3, 4, 5] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact seven_crossing_obstruction g f x xs unit cg cf comm' ga fa signs'
  · change w ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1], [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1], [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1], [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3], [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1], [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3], [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1]] : List (List ℕ)) ++ [[3, 4, 5, 6, 7, 8, 9, 2, 1], [9, 8, 1, 2, 3, 4, 5, 6, 7], [7, 8, 9, 6, 3, 4, 5, 2, 1], [9, 8, 5, 6, 7, 4, 1, 2, 3]] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact never (nine f g cf cg mf mg comm finite ten w hw x xs words signs left right)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw
    · obtain ⟨fa,ga⟩ := witnessed [3, 4, 5, 6, 7, 8, 9, 2, 1] [9, 8, 1, 2, 3, 4, 5, 6, 7] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_shift_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [9, 8, 1, 2, 3, 4, 5, 6, 7] [3, 4, 5, 6, 7, 8, 9, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_shift_obstruction g f x xs unit cg cf comm' ga fa signs'
    · obtain ⟨fa,ga⟩ := witnessed [7, 8, 9, 6, 3, 4, 5, 2, 1] [9, 8, 5, 6, 7, 4, 1, 2, 3] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_middle_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [9, 8, 5, 6, 7, 4, 1, 2, 3] [7, 8, 9, 6, 3, 4, 5, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_middle_obstruction g f x xs unit cg cf comm' ga fa signs'

end OMA.R_mo_200568_R1
