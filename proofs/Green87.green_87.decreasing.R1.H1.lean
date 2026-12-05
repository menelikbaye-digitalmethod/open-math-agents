import OMAReductions.R_Green87_green_87_decreasing_R1

/-!
# Proof of initial strict monotonicity p(2) < p(1) < p(0) for Green's Open Problem 87

For a uniformly random permutation `σ` of `Fin n`, `Green87.i n k` is the proportion of
permutations fixing some subset of cardinality `k`.
1. Every permutation fixes `∅`, so `i n 0 = 1` and `p 0 = 1`.
2. A permutation fails to fix any 1-set iff it is a derangement (`NoOneCycle`), so
   `1 - i n 1 = numDerangements n / n!`. From the derangement recurrence
   `numDerangements (n + 2) = (n + 1) * (numDerangements n + numDerangements (n + 1))`,
   we obtain `1 / 3 ≤ numDerangements n / n! ≤ 3 / 8` for all `n ≥ 3`, giving `p 1 ≤ 2 / 3 < 1 = p 0`.
3. A permutation fails to fix any 2-set iff it has no 2-cycles and at most one fixed point.
   Letting `D2 n` count permutations of `Fin n` with no 1-cycles or 2-cycles (`NoShortCycle`),
   we prove `1 - i (n + 1) 2 = D2 (n + 1) / (n + 1)! + D2 n / n!` and establish the exact
   cycle-splicing recurrence `D2 (n + 3) = (n + 2) * D2 (n + 2) + (n + 2) * (n + 1) * D2 n`.
   From `D2 0 = 1, D2 1 = 0, D2 2 = 0` this yields `D2 n / n! ≥ 1 / 5` for all `n ≥ 3`,
   so `i (n + 1) 1 - i (n + 1) 2 ≥ 1 / 5 + 1 / 5 - 3 / 8 = 1 / 40` for all `n ≥ 3`.
   Passing to the limit gives `p 2 ≤ p 1 - 1 / 40 < p 1`.

Credit: @IvanWest33
-/

namespace OMA.Green87Base

open Filter Topology Equiv

/-- A permutation has no 1-cycles or 2-cycles. -/
private def NoShortCycle {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ x : Fin n, σ x ≠ x ∧ σ (σ x) ≠ x

private instance {n : ℕ} : DecidablePred (@NoShortCycle n) :=
  fun _ => Fintype.decidableForallFintype

/-- Number of permutations of `Fin n` with no 1-cycles or 2-cycles. -/
private def D2 (n : ℕ) : ℕ :=
  Fintype.card {σ : Perm (Fin n) // NoShortCycle σ}

private lemma noShortCycle_conj {n : ℕ} (g σ : Perm (Fin n)) :
    NoShortCycle (g * σ * g⁻¹) ↔ NoShortCycle σ := by
  constructor
  · intro h x
    have hx := h (g x)
    constructor
    · intro hEq
      apply hx.1
      simp [Perm.mul_apply, hEq]
    · intro hEq
      apply hx.2
      simp [Perm.mul_apply, hEq]
  · intro h y
    have hy := h (g⁻¹ y)
    constructor
    · intro hEq
      apply hy.1
      apply g.injective
      simpa [Perm.mul_apply] using hEq
    · intro hEq
      apply hy.2
      apply g.injective
      simpa [Perm.mul_apply] using hEq

/- ### Part 1: `i n 0 = 1` -/

private lemma fixesSet_zero {n : ℕ} (σ : Perm (Fin n)) : Green87.FixesSet σ 0 :=
  ⟨∅, by simp, by simp⟩

private lemma i_zero (n : ℕ) : Green87.i n 0 = 1 := by
  unfold Green87.i
  have hcard : Nat.card {σ : Perm (Fin n) // Green87.FixesSet σ 0} = Nat.card (Perm (Fin n)) := by
    refine Nat.card_congr ?_
    exact
      { toFun := Subtype.val
        invFun := fun σ => ⟨σ, fixesSet_zero σ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  have hpos : (Nat.card (Perm (Fin n)) : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hcard, div_self hpos]

/- ### Part 2: `1 - i n 1 = numDerangements n / n!` and uniform bounds -/

private lemma not_fixesSet_one_iff {n : ℕ} (σ : Perm (Fin n)) :
    ¬ Green87.FixesSet σ 1 ↔ σ ∈ derangements (Fin n) := by
  rw [mem_derangements_iff_fixedPoints_eq_empty]
  constructor
  · intro h
    ext x
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_empty_iff_false, iff_false]
    intro hx
    apply h
    refine ⟨{x}, by simp, ?_⟩
    simp [hx]
  · intro h ⟨s, hcard, himg⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    have hmem : σ x ∈ ({x} : Finset (Fin n)) := by
      rw [← himg]
      exact Finset.mem_image_of_mem σ (Finset.mem_singleton_self x)
    have hx : σ x = x := Finset.mem_singleton.mp hmem
    have : x ∈ Function.fixedPoints σ := hx
    rw [h] at this
    exact this

private lemma one_sub_i_one (n : ℕ) :
    1 - Green87.i n 1 = (numDerangements n : ℝ) / (n.factorial : ℝ) := by
  classical
  unfold Green87.i
  have htotal : Nat.card (Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hcompl :
      Nat.card {σ : Perm (Fin n) // Green87.FixesSet σ 1} + numDerangements n = n.factorial := by
    rw [Nat.card_eq_fintype_card, ← card_derangements_fin_eq_numDerangements]
    have heq :
        Fintype.card (derangements (Fin n)) =
          Fintype.card {σ : Perm (Fin n) // ¬ Green87.FixesSet σ 1} := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨σ, hσ⟩ => ⟨σ, (not_fixesSet_one_iff σ).mpr hσ⟩
          invFun := fun ⟨σ, hσ⟩ => ⟨σ, (not_fixesSet_one_iff σ).mp hσ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [heq, Fintype.card_subtype_compl, Fintype.card_perm, Fintype.card_fin]
    have hle : Fintype.card {σ : Perm (Fin n) // Green87.FixesSet σ 1} ≤ n.factorial := by
      calc Fintype.card {σ : Perm (Fin n) // Green87.FixesSet σ 1}
          ≤ Fintype.card (Perm (Fin n)) := Fintype.card_subtype_le _
        _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    omega
  have hpos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [htotal]
  have hreal : (Nat.card {σ : Perm (Fin n) // Green87.FixesSet σ 1} : ℝ) + (numDerangements n : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hcompl
  field_simp [hpos]
  linarith

private lemma numDerangements_bounds :
    ∀ n : ℕ, 3 ≤ n →
      n.factorial ≤ 3 * numDerangements n ∧ 8 * numDerangements n ≤ 3 * n.factorial := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 3 =>
      have h3 : numDerangements 3 = 2 := by
        simp [numDerangements_add_two]
      norm_num [h3, Nat.factorial]
    | 4 =>
      have h4 : numDerangements 4 = 9 := by
        simp [numDerangements_add_two]
      norm_num [h4, Nat.factorial]
    | m + 5 =>
      have hm1 := ih (m + 3) (by omega) (by omega)
      have hm2 := ih (m + 4) (by omega) (by omega)
      have hrec : numDerangements (m + 5) =
          (m + 4) * (numDerangements (m + 3) + numDerangements (m + 4)) :=
        numDerangements_add_two (m + 3)
      have hfac : (m + 5).factorial = (m + 4) * ((m + 3).factorial + (m + 4).factorial) := by
        rw [Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3)]
        ring
      rw [hrec, hfac]
      constructor <;> nlinarith

/- ### Part 3: Characterization of `¬ FixesSet σ 2` and formula for `1 - i (n + 1) 2` -/

/-- Permutations with a unique fixed point and no 2-cycles elsewhere. -/
private def UniqueFixedNoTwoCycle {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ x : Fin n, σ x = x ∧ ∀ y : Fin n, y ≠ x → σ y ≠ y ∧ σ (σ y) ≠ y

private lemma not_fixesSet_two_iff {n : ℕ} (σ : Perm (Fin n)) :
    ¬ Green87.FixesSet σ 2 ↔ NoShortCycle σ ∨ UniqueFixedNoTwoCycle σ := by
  constructor
  · intro h
    have hno_pair : ∀ a b : Fin n, a ≠ b → ¬ (σ a = a ∧ σ b = b) := by
      intro a b hab ⟨ha, hb⟩
      apply h
      refine ⟨{a, b}, Finset.card_pair hab, ?_⟩
      simp [ha, hb]
    have hno_swap : ∀ a b : Fin n, a ≠ b → ¬ (σ a = b ∧ σ b = a) := by
      intro a b hab ⟨ha, hb⟩
      apply h
      refine ⟨{a, b}, Finset.card_pair hab, ?_⟩
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inr ha
        · exact Or.inl hb
      · rintro (rfl | rfl)
        · exact ⟨b, Or.inr rfl, hb⟩
        · exact ⟨a, Or.inl rfl, ha⟩
    by_cases hfix : ∃ x : Fin n, σ x = x
    · right
      obtain ⟨x, hx⟩ := hfix
      refine ⟨x, hx, fun y hy => ?_⟩
      have hny : σ y ≠ y := fun hyEq => hno_pair y x hy ⟨hyEq, hx⟩
      have hn2 : σ (σ y) ≠ y := fun h2 => hno_swap y (σ y) hny.symm ⟨rfl, h2⟩
      exact ⟨hny, hn2⟩
    · left
      intro y
      have hny : σ y ≠ y := fun hyEq => hfix ⟨y, hyEq⟩
      have hn2 : σ (σ y) ≠ y := fun h2 => hno_swap y (σ y) hny.symm ⟨rfl, h2⟩
      exact ⟨hny, hn2⟩
  · intro h ⟨s, hcard, himg⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha_mem : σ a ∈ ({a, b} : Finset (Fin n)) := by
      rw [← himg]
      exact Finset.mem_image_of_mem σ (by simp)
    have hb_mem : σ b ∈ ({a, b} : Finset (Fin n)) := by
      rw [← himg]
      exact Finset.mem_image_of_mem σ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have hcases : (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a) := by
      rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
      · exact absurd (σ.injective (ha.trans hb.symm)) hab
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact absurd (σ.injective (ha.trans hb.symm)) hab
    rcases h with h0 | ⟨x, hxfix, hx⟩
    · rcases hcases with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact (h0 a).1 ha
      · exact (h0 a).2 (by rw [ha, hb])
    · rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · by_cases hax : a = x
        · subst hax
          exact (hx b hab.symm).1 hb
        · exact (hx a hax).1 ha
      · by_cases hax : a = x
        · subst hax
          exact hab (by rw [← ha, hxfix])
        · exact (hx a hax).2 (by rw [ha, hb])

/-- Lift a permutation of `Fin n` to a permutation of `Fin (n + 1)` fixing `0`. -/
private def liftZero {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (τ i).succ)
  invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
  left_inv := fun x => Fin.cases (by simp) (fun i => by simp) x
  right_inv := fun x => Fin.cases (by simp) (fun i => by simp) x

private lemma liftZero_zero {n : ℕ} (τ : Perm (Fin n)) : liftZero τ 0 = 0 := rfl

private lemma liftZero_succ {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    liftZero τ i.succ = (τ i).succ := rfl

/-- Restrict a permutation of `Fin (n + 1)` fixing `0` to `Fin n`. -/
private def restrictZero {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : σ 0 = 0) : Perm (Fin n) where
  toFun i := (σ i.succ).pred (by
    intro h
    have := σ.injective (h.trans h0.symm)
    exact Fin.succ_ne_zero i this)
  invFun i := (σ.symm i.succ).pred (by
    intro h
    have h0' : σ.symm 0 = 0 := σ.injective (by simp [h0])
    have := σ.symm.injective (h.trans h0'.symm)
    exact Fin.succ_ne_zero i this)
  left_inv i := by
    apply Fin.succ_injective
    simp
  right_inv i := by
    apply Fin.succ_injective
    simp

private lemma restrictZero_succ {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : σ 0 = 0) (i : Fin n) :
    (restrictZero σ h0 i).succ = σ i.succ := by
  simp [restrictZero]

private lemma liftZero_restrictZero {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : σ 0 = 0) :
    liftZero (restrictZero σ h0) = σ := by
  refine Equiv.ext fun x => ?_
  refine Fin.cases ?_ (fun i => ?_) x
  · exact h0.symm
  · exact restrictZero_succ σ h0 i

private lemma restrictZero_liftZero {n : ℕ} (τ : Perm (Fin n)) :
    restrictZero (liftZero τ) (liftZero_zero τ) = τ := by
  refine Equiv.ext fun i => ?_
  apply Fin.succ_injective
  rw [restrictZero_succ, liftZero_succ]

private lemma noShortCycle_restrictZero_iff {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : σ 0 = 0) :
    NoShortCycle (restrictZero σ h0) ↔ ∀ y : Fin (n + 1), y ≠ 0 → σ y ≠ y ∧ σ (σ y) ≠ y := by
  constructor
  · intro h y hy
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hy
    have hi := h i
    constructor
    · intro hEq
      apply hi.1
      apply Fin.succ_injective
      rw [restrictZero_succ, hEq]
    · intro hEq
      apply hi.2
      apply Fin.succ_injective
      rw [restrictZero_succ, restrictZero_succ, hEq]
  · intro h i
    have hi := h i.succ (Fin.succ_ne_zero i)
    constructor
    · intro hEq
      apply hi.1
      rw [← restrictZero_succ σ h0 i, hEq]
    · intro hEq
      apply hi.2
      rw [← restrictZero_succ σ h0 i, ← restrictZero_succ σ h0 (restrictZero σ h0 i), hEq]

private lemma card_uniqueFixedNoTwoCycle (n : ℕ) :
    Nat.card {σ : Perm (Fin (n + 1)) // UniqueFixedNoTwoCycle σ} = (n + 1) * D2 n := by
  have huniq : ∀ {σ : Perm (Fin (n + 1))} {x y : Fin (n + 1)},
      (σ x = x ∧ ∀ z, z ≠ x → σ z ≠ z ∧ σ (σ z) ≠ z) →
      (σ y = y ∧ ∀ z, z ≠ y → σ z ≠ z ∧ σ (σ z) ≠ z) → x = y := by
    intro σ x y hx hy
    by_contra hne
    exact (hx.2 y (Ne.symm hne)).1 hy.1
  let e : {σ : Perm (Fin (n + 1)) // UniqueFixedNoTwoCycle σ} ≃
      Fin (n + 1) × {τ : Perm (Fin n) // NoShortCycle τ} :=
    { toFun := fun ⟨σ, hσ⟩ =>
        let x := Classical.choose hσ
        have hx : σ x = x ∧ ∀ y, y ≠ x → σ y ≠ y ∧ σ (σ y) ≠ y := Classical.choose_spec hσ
        let g := swap (0 : Fin (n + 1)) x
        let σ' := g * σ * g
        have h0 : σ' 0 = 0 := by
          simp [σ', g, Perm.mul_apply, hx.1]
        have hns : ∀ y : Fin (n + 1), y ≠ 0 → σ' y ≠ y ∧ σ' (σ' y) ≠ y := by
          intro y hy
          have hgy : g y ≠ x := by
            intro hEq
            apply hy
            have := congrArg g hEq
            simp [g] at this
            exact this
          have h1 := hx.2 (g y) hgy
          constructor
          · intro hEq
            apply h1.1
            have := congrArg g hEq
            simpa [σ', g, Perm.mul_apply] using this
          · intro hEq
            apply h1.2
            have := congrArg g hEq
            simpa [σ', g, Perm.mul_apply] using this
        ⟨x, ⟨restrictZero σ' h0, (noShortCycle_restrictZero_iff σ' h0).mpr hns⟩⟩
      invFun := fun ⟨x, ⟨τ, hτ⟩⟩ =>
        let g := swap (0 : Fin (n + 1)) x
        let σ' := liftZero τ
        let σ := g * σ' * g
        have h0 : σ' 0 = 0 := liftZero_zero τ
        have hns' : ∀ y : Fin (n + 1), y ≠ 0 → σ' y ≠ y ∧ σ' (σ' y) ≠ y :=
          (noShortCycle_restrictZero_iff σ' h0).mp (by simpa [σ', restrictZero_liftZero] using hτ)
        have hσ : UniqueFixedNoTwoCycle σ := by
          refine ⟨x, ?_, fun y hy => ?_⟩
          · simp [σ, g, Perm.mul_apply, h0]
          · have hgy : g y ≠ 0 := by
              intro hEq
              apply hy
              have := congrArg g hEq
              simp [g] at this
              exact this
            have h1 := hns' (g y) hgy
            constructor
            · intro hEq
              apply h1.1
              have := congrArg g hEq
              simpa [σ, g, Perm.mul_apply] using this
            · intro hEq
              apply h1.2
              have := congrArg g hEq
              simpa [σ, g, Perm.mul_apply] using this
        ⟨σ, hσ⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        dsimp only
        have hx := Classical.choose_spec hσ
        have h0 : (swap (0 : Fin (n + 1)) (Classical.choose hσ) * σ *
            swap (0 : Fin (n + 1)) (Classical.choose hσ)) 0 = 0 := by
          simp [Perm.mul_apply, hx.1]
        rw [liftZero_restrictZero _ h0]
        refine Equiv.ext fun y => ?_
        simp [Perm.mul_apply]
      right_inv := fun ⟨x, ⟨τ, hτ⟩⟩ => by
        dsimp only
        let g := swap (0 : Fin (n + 1)) x
        let σ := g * liftZero τ * g
        have h0 : liftZero τ 0 = 0 := liftZero_zero τ
        have hns' : ∀ y : Fin (n + 1), y ≠ 0 →
            liftZero τ y ≠ y ∧ liftZero τ (liftZero τ y) ≠ y :=
          (noShortCycle_restrictZero_iff (liftZero τ) h0).mp
            (by simpa [restrictZero_liftZero] using hτ)
        have hx_prop : σ x = x ∧ ∀ y, y ≠ x → σ y ≠ y ∧ σ (σ y) ≠ y := by
          refine ⟨by simp [σ, g, Perm.mul_apply, h0], fun y hy => ?_⟩
          have hgy : g y ≠ 0 := by
            intro hEq
            apply hy
            have := congrArg g hEq
            simp [g] at this
            exact this
          have h1 := hns' (g y) hgy
          constructor
          · intro hEq
            apply h1.1
            have := congrArg g hEq
            simpa [σ, g, Perm.mul_apply] using this
          · intro hEq
            apply h1.2
            have := congrArg g hEq
            simpa [σ, g, Perm.mul_apply] using this
        have hchoose :
            ∀ h : UniqueFixedNoTwoCycle (swap (0 : Fin (n + 1)) x * liftZero τ * swap 0 x),
              Classical.choose h = x :=
          fun h => huniq (Classical.choose_spec h) hx_prop
        apply Prod.ext
        · exact hchoose _
        · apply Subtype.ext
          refine Equiv.ext fun i => ?_
          apply Fin.succ_injective
          rw [restrictZero_succ, hchoose]
          simp [Perm.mul_apply, liftZero_succ] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rfl

private lemma one_sub_i_two (n : ℕ) :
    1 - Green87.i (n + 1) 2 =
      (D2 (n + 1) : ℝ) / ((n + 1).factorial : ℝ) + (D2 n : ℝ) / (n.factorial : ℝ) := by
  classical
  have hdisj : ∀ σ : Perm (Fin (n + 1)), ¬ (NoShortCycle σ ∧ UniqueFixedNoTwoCycle σ) := by
    intro σ ⟨h0, x, hx, _⟩
    exact (h0 x).1 hx
  have hcard_not :
      Fintype.card {σ : Perm (Fin (n + 1)) // ¬ Green87.FixesSet σ 2} =
        D2 (n + 1) + (n + 1) * D2 n := by
    have heq :
        {σ : Perm (Fin (n + 1)) // ¬ Green87.FixesSet σ 2} ≃
          {σ : Perm (Fin (n + 1)) // NoShortCycle σ} ⊕
            {σ : Perm (Fin (n + 1)) // UniqueFixedNoTwoCycle σ} :=
      { toFun := fun ⟨σ, hσ⟩ =>
          if h0 : NoShortCycle σ then Sum.inl ⟨σ, h0⟩
          else Sum.inr ⟨σ, ((not_fixesSet_two_iff σ).mp hσ).resolve_left h0⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨σ, h0⟩ => ⟨σ, (not_fixesSet_two_iff σ).mpr (Or.inl h0)⟩
          | Sum.inr ⟨σ, h1⟩ => ⟨σ, (not_fixesSet_two_iff σ).mpr (Or.inr h1)⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          by_cases h0 : NoShortCycle σ <;> simp [h0]
        right_inv := fun s => by
          cases s with
          | inl p =>
            rcases p with ⟨σ, h0⟩
            simp [h0]
          | inr p =>
            rcases p with ⟨σ, h1⟩
            have h0 : ¬ NoShortCycle σ := fun h => hdisj σ ⟨h, h1⟩
            simp [h0] }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr heq, Nat.card_sum, Nat.card_eq_fintype_card,
      card_uniqueFixedNoTwoCycle]
    rfl
  unfold Green87.i
  have htotal : Nat.card (Perm (Fin (n + 1))) = (n + 1).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hsum :
      Nat.card {σ : Perm (Fin (n + 1)) // Green87.FixesSet σ 2} +
        (D2 (n + 1) + (n + 1) * D2 n) = (n + 1).factorial := by
    rw [Nat.card_eq_fintype_card, ← hcard_not, Fintype.card_subtype_compl, Fintype.card_perm,
      Fintype.card_fin]
    have hle : Fintype.card {σ : Perm (Fin (n + 1)) // Green87.FixesSet σ 2} ≤ (n + 1).factorial := by
      calc Fintype.card {σ : Perm (Fin (n + 1)) // Green87.FixesSet σ 2}
          ≤ Fintype.card (Perm (Fin (n + 1))) := Fintype.card_subtype_le _
        _ = (n + 1).factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    omega
  rw [htotal]
  have hreal : (Nat.card {σ : Perm (Fin (n + 1)) // Green87.FixesSet σ 2} : ℝ) +
      ((D2 (n + 1) : ℝ) + ((n + 1 : ℕ) : ℝ) * (D2 n : ℝ)) = ((n + 1).factorial : ℝ) := by
    exact_mod_cast hsum
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hpos1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hpos0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hpos1, hpos0]
  rw [hfac] at hreal ⊢
  nlinarith

/- ### Part 4: Exact cycle-splicing recurrence for `D2` -/

private lemma fin_one_ne_zero (n : ℕ) : (1 : Fin (n + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < n + 3 by omega)] at this

private lemma fin_two_ne_zero (n : ℕ) : (2 : Fin (n + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at this

private lemma fin_two_ne_one (n : ℕ) : (2 : Fin (n + 3)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < n + 3 by omega),
    Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at this

private lemma fin_succ_zero_eq_one (n : ℕ) : (0 : Fin (n + 2)).succ = (1 : Fin (n + 3)) := by
  apply Fin.ext
  simp [Nat.mod_eq_of_lt (show 1 < n + 3 by omega)]

private lemma fin_succ_succ_zero_eq_two (n : ℕ) :
    (0 : Fin (n + 1)).succ.succ = (2 : Fin (n + 3)) := by
  apply Fin.ext
  simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]

private lemma fin_succ3_ne_zero {n : ℕ} (i : Fin n) : i.succ.succ.succ ≠ 0 :=
  Fin.succ_ne_zero _

private lemma fin_succ3_ne_one {n : ℕ} (i : Fin n) : i.succ.succ.succ ≠ 1 := by
  rw [← fin_succ_zero_eq_one]
  intro h
  exact Fin.succ_ne_zero _ (Fin.succ_injective _ h)

private lemma fin_succ3_ne_two {n : ℕ} (i : Fin n) : i.succ.succ.succ ≠ 2 := by
  rw [← fin_succ_succ_zero_eq_two]
  intro h
  exact Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h))

/-- The canonical 3-cycle `(0 1 2)` on `Fin (n + 3)`. -/
private def cycleThree (n : ℕ) : Perm (Fin (n + 3)) :=
  swap 0 1 * swap 1 2

private lemma cycleThree_zero (n : ℕ) : cycleThree n 0 = 1 := by
  simp [cycleThree, Perm.mul_apply,
    swap_apply_of_ne_of_ne (fin_one_ne_zero n).symm (fin_two_ne_zero n).symm]

private lemma cycleThree_one (n : ℕ) : cycleThree n 1 = 2 := by
  simp [cycleThree, Perm.mul_apply,
    swap_apply_of_ne_of_ne (fin_two_ne_zero n) (fin_two_ne_one n)]

private lemma cycleThree_two (n : ℕ) : cycleThree n 2 = 0 := by
  simp [cycleThree, Perm.mul_apply]

private lemma cycleThree_succ3 {n : ℕ} (i : Fin n) :
    cycleThree n i.succ.succ.succ = i.succ.succ.succ := by
  simp [cycleThree, Perm.mul_apply,
    swap_apply_of_ne_of_ne (fin_succ3_ne_one i) (fin_succ3_ne_two i),
    swap_apply_of_ne_of_ne (fin_succ3_ne_zero i) (fin_succ3_ne_one i)]

/-- Lift a permutation of `Fin n` to `Fin (n + 3)` with a 3-cycle `(0 1 2)` on the first three
coordinates. -/
private def liftThree {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 3)) :=
  cycleThree n * liftZero (liftZero (liftZero τ))

private lemma liftThree_zero {n : ℕ} (τ : Perm (Fin n)) : liftThree τ 0 = 1 := by
  simp [liftThree, Perm.mul_apply, liftZero_zero, cycleThree_zero]

private lemma liftThree_one {n : ℕ} (τ : Perm (Fin n)) : liftThree τ 1 = 2 := by
  rw [liftThree, Perm.mul_apply, ← fin_succ_zero_eq_one, liftZero_succ, liftZero_zero,
    fin_succ_zero_eq_one, cycleThree_one]

private lemma liftThree_two {n : ℕ} (τ : Perm (Fin n)) : liftThree τ 2 = 0 := by
  rw [liftThree, Perm.mul_apply, ← fin_succ_succ_zero_eq_two, liftZero_succ, liftZero_succ,
    liftZero_zero, fin_succ_succ_zero_eq_two, cycleThree_two]

private lemma liftThree_succ3 {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    liftThree τ i.succ.succ.succ = (τ i).succ.succ.succ := by
  simp [liftThree, Perm.mul_apply, liftZero_succ, cycleThree_succ3]

private lemma liftThree_injective {n : ℕ} : Function.Injective (@liftThree n) := by
  intro τ₁ τ₂ h
  refine Equiv.ext fun i => ?_
  have hi : liftThree τ₁ i.succ.succ.succ = liftThree τ₂ i.succ.succ.succ := by rw [h]
  rw [liftThree_succ3, liftThree_succ3] at hi
  exact Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ hi))

/-- Restrict a permutation of `Fin (n + 3)` with 3-cycle `(0 1 2)` to `Fin n`. -/
private def restrictThree {n : ℕ} (σ : Perm (Fin (n + 3)))
    (h0 : σ 0 = 1) (h1 : σ 1 = 2) (h2 : σ 2 = 0) : Perm (Fin n) :=
  let σ0 : Perm (Fin (n + 3)) := (cycleThree n)⁻¹ * σ
  have hσ0_0 : σ0 0 = 0 := by
    apply (cycleThree n).injective
    simp [σ0, Perm.mul_apply, h0, cycleThree_zero]
  have hσ0_1 : σ0 1 = 1 := by
    apply (cycleThree n).injective
    simp [σ0, Perm.mul_apply, h1, cycleThree_one]
  have hσ0_2 : σ0 2 = 2 := by
    apply (cycleThree n).injective
    simp [σ0, Perm.mul_apply, h2, cycleThree_two]
  let σ1 : Perm (Fin (n + 2)) := restrictZero σ0 hσ0_0
  have hσ1_0 : σ1 0 = 0 := by
    apply Fin.succ_injective
    rw [restrictZero_succ, fin_succ_zero_eq_one, hσ0_1]
  have hσ1_1 : σ1 (0 : Fin (n + 1)).succ = (0 : Fin (n + 1)).succ := by
    apply Fin.succ_injective
    rw [restrictZero_succ, fin_succ_succ_zero_eq_two, hσ0_2]
  let σ2 : Perm (Fin (n + 1)) := restrictZero σ1 hσ1_0
  have hσ2_0 : σ2 0 = 0 := by
    apply Fin.succ_injective
    rw [restrictZero_succ, hσ1_1]
  restrictZero σ2 hσ2_0

private lemma liftThree_restrictThree {n : ℕ} (σ : Perm (Fin (n + 3)))
    (h0 : σ 0 = 1) (h1 : σ 1 = 2) (h2 : σ 2 = 0) :
    liftThree (restrictThree σ h0 h1 h2) = σ := by
  dsimp only [liftThree, restrictThree]
  rw [liftZero_restrictZero, liftZero_restrictZero, liftZero_restrictZero]
  group

private lemma noShortCycle_liftThree_iff {n : ℕ} (τ : Perm (Fin n)) :
    NoShortCycle (liftThree τ) ↔ NoShortCycle τ := by
  constructor
  · intro h i
    have hi := h i.succ.succ.succ
    rw [liftThree_succ3, liftThree_succ3] at hi
    constructor
    · intro hEq; exact hi.1 (by rw [hEq])
    · intro hEq; exact hi.2 (by rw [hEq])
  · intro h x
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => ?_))) x
    · simp [liftThree_zero, liftThree_one, fin_two_ne_zero]
    · rw [fin_succ_zero_eq_one]
      simp [liftThree_one, liftThree_two, fin_two_ne_one]
    · rw [fin_succ_succ_zero_eq_two]
      rw [liftThree_two, liftThree_zero]
      exact ⟨(fin_two_ne_zero n).symm, (fin_two_ne_one n).symm⟩
    · rw [liftThree_succ3, liftThree_succ3]
      have hi := h i
      constructor
      · intro hEq
        exact hi.1 (Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ hEq)))
      · intro hEq
        exact hi.2 (Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ hEq)))

/-- Canonical permutation of `Fin (n + 3)` fixing `0` and sending `1 ↦ a`, `2 ↦ b`. -/
private def alignThree {n : ℕ} (a b : Fin (n + 3)) : Perm (Fin (n + 3)) :=
  swap 1 a * swap 2 (swap 1 a b)

private lemma alignThree_zero {n : ℕ} {a b : Fin (n + 3)} (ha : a ≠ 0) (hb : b ≠ 0) :
    alignThree a b 0 = 0 := by
  have h10 : (1 : Fin (n + 3)) ≠ 0 := fin_one_ne_zero n
  have h20 : (2 : Fin (n + 3)) ≠ 0 := fin_two_ne_zero n
  have hsb : swap (1 : Fin (n + 3)) a b ≠ 0 := by
    intro h
    have := congrArg (swap (1 : Fin (n + 3)) a) h
    rw [swap_apply_self, swap_apply_of_ne_of_ne h10.symm ha.symm] at this
    exact hb this
  simp [alignThree, Perm.mul_apply, swap_apply_of_ne_of_ne h20.symm hsb.symm,
    swap_apply_of_ne_of_ne h10.symm ha.symm]

private lemma alignThree_one {n : ℕ} {a b : Fin (n + 3)} (hab : a ≠ b) :
    alignThree a b 1 = a := by
  have h21 : (2 : Fin (n + 3)) ≠ 1 := fin_two_ne_one n
  have hsb : swap (1 : Fin (n + 3)) a b ≠ 1 := by
    intro h
    have := congrArg (swap (1 : Fin (n + 3)) a) h
    rw [swap_apply_self, swap_apply_left] at this
    exact hab this.symm
  simp [alignThree, Perm.mul_apply, swap_apply_of_ne_of_ne h21.symm hsb.symm]

private lemma alignThree_two {n : ℕ} (a b : Fin (n + 3)) :
    alignThree a b 2 = b := by
  simp [alignThree, Perm.mul_apply]

/-- Case A of the `D2` recurrence: permutations where `0` lies in a 3-cycle. -/
private lemma card_noShortCycle_threeCycle (n : ℕ) :
    Fintype.card {σ : Perm (Fin (n + 3)) // NoShortCycle σ ∧ σ (σ (σ 0)) = 0} =
      (n + 2) * (n + 1) * D2 n := by
  classical
  let Pair := {p : {x : Fin (n + 3) // x ≠ 0} × {x : Fin (n + 3) // x ≠ 0} // p.1 ≠ p.2}
  let e : {σ : Perm (Fin (n + 3)) // NoShortCycle σ ∧ σ (σ (σ 0)) = 0} ≃
      Pair × {τ : Perm (Fin n) // NoShortCycle τ} :=
    { toFun := fun ⟨σ, hns, h3⟩ =>
        let a := σ 0
        let b := σ (σ 0)
        have ha : a ≠ 0 := (hns 0).1
        have hb : b ≠ 0 := (hns 0).2
        have hab : a ≠ b := fun hEq => (hns a).1 hEq.symm
        let g := alignThree a b
        let σ' := g⁻¹ * σ * g
        have hg0 : g 0 = 0 := alignThree_zero ha hb
        have hg1 : g 1 = a := alignThree_one hab
        have hg2 : g 2 = b := alignThree_two a b
        have h0' : σ' 0 = 1 := by
          apply g.injective
          simp [σ', Perm.mul_apply, hg0, hg1, a]
        have h1' : σ' 1 = 2 := by
          apply g.injective
          simp [σ', Perm.mul_apply, hg1, hg2, a, b]
        have h2' : σ' 2 = 0 := by
          apply g.injective
          simp [σ', Perm.mul_apply, hg2, hg0, b, h3]
        have hns' : NoShortCycle σ' := by
          have : σ' = g⁻¹ * σ * (g⁻¹)⁻¹ := by simp [σ']
          rw [this, noShortCycle_conj]
          exact hns
        have hτ : NoShortCycle (restrictThree σ' h0' h1' h2') := by
          rw [← noShortCycle_liftThree_iff, liftThree_restrictThree]
          exact hns'
        ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun h => hab (congrArg Subtype.val h)⟩,
          ⟨restrictThree σ' h0' h1' h2', hτ⟩⟩
      invFun := fun ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab'⟩, ⟨τ, hτ⟩⟩ =>
        have hab : a ≠ b := fun h => hab' (Subtype.ext h)
        let g := alignThree a b
        let σ := g * liftThree τ * g⁻¹
        have hg0 : g 0 = 0 := alignThree_zero ha hb
        have hg1 : g 1 = a := alignThree_one hab
        have hg2 : g 2 = b := alignThree_two a b
        have hgi0 : g⁻¹ 0 = 0 := g.injective (by simp [hg0])
        have hgi1 : g⁻¹ a = 1 := g.injective (by simp [hg1])
        have hgi2 : g⁻¹ b = 2 := g.injective (by simp [hg2])
        have hns : NoShortCycle σ := (noShortCycle_conj g (liftThree τ)).mpr
          ((noShortCycle_liftThree_iff τ).mpr hτ)
        have h3 : σ (σ (σ 0)) = 0 := by
          have s1 : σ 0 = a := by simp [σ, Perm.mul_apply, hgi0, liftThree_zero, hg1]
          have s2 : σ a = b := by simp [σ, Perm.mul_apply, hgi1, liftThree_one, hg2]
          have s3 : σ b = 0 := by simp [σ, Perm.mul_apply, hgi2, liftThree_two, hg0]
          rw [s1, s2, s3]
        ⟨σ, hns, h3⟩
      left_inv := fun ⟨σ, hns, h3⟩ => by
        apply Subtype.ext
        dsimp only
        let a := σ 0
        let b := σ (σ 0)
        let g := alignThree a b
        have ha : a ≠ 0 := (hns 0).1
        have hb : b ≠ 0 := (hns 0).2
        have hab : a ≠ b := fun hEq => (hns a).1 hEq.symm
        have hg0 : g 0 = 0 := alignThree_zero ha hb
        have hg1 : g 1 = a := alignThree_one hab
        have hg2 : g 2 = b := alignThree_two a b
        have h0' : (g⁻¹ * σ * g) 0 = 1 := by
          apply g.injective; simp [Perm.mul_apply, hg0, hg1, a]
        have h1' : (g⁻¹ * σ * g) 1 = 2 := by
          apply g.injective; simp [Perm.mul_apply, hg1, hg2, a, b]
        have h2' : (g⁻¹ * σ * g) 2 = 0 := by
          apply g.injective; simp [Perm.mul_apply, hg2, hg0, b, h3]
        change g * liftThree (restrictThree (g⁻¹ * σ * g) h0' h1' h2') * g⁻¹ = σ
        rw [liftThree_restrictThree (g⁻¹ * σ * g) h0' h1' h2']
        group
      right_inv := fun ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab'⟩, ⟨τ, hτ⟩⟩ => by
        have hab : a ≠ b := fun h => hab' (Subtype.ext h)
        dsimp only
        let g := alignThree a b
        let σ := g * liftThree τ * g⁻¹
        have hg0 : g 0 = 0 := alignThree_zero ha hb
        have hg1 : g 1 = a := alignThree_one hab
        have hg2 : g 2 = b := alignThree_two a b
        have hgi0 : g⁻¹ 0 = 0 := g.injective (by simp [hg0])
        have hgi1 : g⁻¹ a = 1 := g.injective (by simp [hg1])
        have hgi2 : g⁻¹ b = 2 := g.injective (by simp [hg2])
        have s1 : σ 0 = a := by simp [σ, Perm.mul_apply, hgi0, liftThree_zero, hg1]
        have s2 : σ (σ 0) = b := by rw [s1]; simp [σ, Perm.mul_apply, hgi1, liftThree_one, hg2]
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext <;> apply Subtype.ext
          · exact s1
          · exact s2
        · apply Subtype.ext
          apply liftThree_injective
          rw [liftThree_restrictThree]
          have hg_eq : alignThree (σ 0) (σ (σ 0)) = g := by rw [s2, s1]
          rw [hg_eq]
          dsimp only [g]
          group }
  have hcard_nz : Fintype.card {x : Fin (n + 3) // x ≠ 0} = n + 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin (n + 3) // x = 0} = 1 := Fintype.card_unique
    omega
  have hcard_pair : Fintype.card Pair = (n + 2) * (n + 1) := by
    let eP : Pair ≃ Σ a : {x : Fin (n + 3) // x ≠ 0}, {b : {x : Fin (n + 3) // x ≠ 0} // b ≠ a} :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ => ⟨a, ⟨b, Ne.symm hab⟩⟩
        invFun := fun ⟨a, ⟨b, hba⟩⟩ => ⟨⟨a, b⟩, Ne.symm hba⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr eP, Fintype.card_sigma]
    have hfiber : ∀ a : {x : Fin (n + 3) // x ≠ 0},
        Fintype.card {b : {x : Fin (n + 3) // x ≠ 0} // b ≠ a} = n + 1 := by
      intro a
      rw [Fintype.card_subtype_compl, hcard_nz]
      have h1 : Fintype.card {b : {x : Fin (n + 3) // x ≠ 0} // b = a} = 1 := Fintype.card_unique
      omega
    simp [hfiber, hcard_nz]
  rw [Fintype.card_congr e, Fintype.card_prod, hcard_pair]
  rfl

/-- Case B of the `D2` recurrence: permutations where `0` lies in a cycle of length at least `4`. -/
private lemma card_noShortCycle_longCycle (n : ℕ) :
    Fintype.card {σ : Perm (Fin (n + 3)) // NoShortCycle σ ∧ σ (σ (σ 0)) ≠ 0} =
      (n + 2) * D2 (n + 2) := by
  classical
  let e : {σ : Perm (Fin (n + 3)) // NoShortCycle σ ∧ σ (σ (σ 0)) ≠ 0} ≃
      {j : Fin (n + 3) // j ≠ 0} × {τ : Perm (Fin (n + 2)) // NoShortCycle τ} :=
    { toFun := fun ⟨σ, hns, h3⟩ =>
        let j := σ 0
        have hj : j ≠ 0 := (hns 0).1
        let σ' := swap 0 j * σ
        have h0' : σ' 0 = 0 := by simp [σ', j, Perm.mul_apply]
        have hns' : ∀ y : Fin (n + 3), y ≠ 0 → σ' y ≠ y ∧ σ' (σ' y) ≠ y := by
          let p := σ.symm 0
          have hp0 : p ≠ 0 := by
            intro h
            have := congrArg σ h
            simp [p] at this
            exact hj this.symm
          have hpj : p ≠ j := by
            intro h
            have := congrArg σ h
            simp [p, j] at this
            exact (hns 0).2 this.symm
          have hσjp : σ j ≠ p := by
            intro h
            have := congrArg σ h
            simp [p, j] at this
            exact h3 this
          have hσ'p : σ' p = j := by simp [σ', p, Perm.mul_apply]
          have hσ'_other : ∀ x : Fin (n + 3), x ≠ 0 → x ≠ p → σ' x = σ x := by
            intro x hx0 hxp
            have h1 : σ x ≠ 0 := by
              intro h; exact hxp (σ.injective (by simp [p, h]))
            have h2 : σ x ≠ j := by
              intro h; exact hx0 (σ.injective h)
            simp [σ', Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
          intro y hy0
          by_cases hyp : y = p
          · subst hyp
            constructor
            · rw [hσ'p]; exact hpj.symm
            · rw [hσ'p, hσ'_other j hj hpj.symm]; exact hσjp
          · have h1 : σ' y = σ y := hσ'_other y hy0 hyp
            constructor
            · rw [h1]; exact (hns y).1
            · by_cases h2 : σ y = p
              · rw [h1, h2, hσ'p]
                intro hEq
                subst hEq
                exact hσjp h2
              · have hσy0 : σ y ≠ 0 := by
                  intro h; exact hyp (σ.injective (by simp [p, h]))
                rw [h1, hσ'_other (σ y) hσy0 h2]
                exact (hns y).2
        ⟨⟨j, hj⟩, ⟨restrictZero σ' h0', (noShortCycle_restrictZero_iff σ' h0').mpr hns'⟩⟩
      invFun := fun ⟨⟨j, hj⟩, ⟨τ, hτ⟩⟩ =>
        let σ' := liftZero τ
        have h0' : σ' 0 = 0 := liftZero_zero τ
        have hns' : ∀ y : Fin (n + 3), y ≠ 0 → σ' y ≠ y ∧ σ' (σ' y) ≠ y :=
          (noShortCycle_restrictZero_iff σ' h0').mp (by simpa [σ', restrictZero_liftZero] using hτ)
        let σ := swap 0 j * σ'
        let p := σ'.symm j
        have hp0 : p ≠ 0 := by
          intro h
          have := congrArg σ' h
          simp [p, h0'] at this
          exact hj this
        have hpj : p ≠ j := by
          intro h
          have := congrArg σ' h
          simp [p] at this
          exact (hns' j hj).1 this.symm
        have hσ'jp : σ' j ≠ p := by
          intro h
          have := congrArg σ' h
          simp [p] at this
          exact (hns' j hj).2 this
        have hσ0 : σ 0 = j := by simp [σ, Perm.mul_apply, h0']
        have hσp : σ p = 0 := by simp [σ, p, Perm.mul_apply]
        have hσ_other : ∀ x : Fin (n + 3), x ≠ 0 → x ≠ p → σ x = σ' x := by
          intro x hx0 hxp
          have h1 : σ' x ≠ 0 := by
            intro h; exact hx0 (σ'.injective (h.trans h0'.symm))
          have h2 : σ' x ≠ j := by
            intro h; exact hxp (σ'.injective (by simp [p, h]))
          simp [σ, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
        have hns : NoShortCycle σ := by
          intro x
          by_cases hx0 : x = 0
          · subst hx0
            rw [hσ0, hσ_other j hj hpj.symm]
            exact ⟨hj, fun h => hj (σ'.injective (h.trans h0'.symm))⟩
          · by_cases hxp : x = p
            · subst hxp
              rw [hσp, hσ0]
              exact ⟨hp0.symm, hpj.symm⟩
            · have h1 : σ x = σ' x := hσ_other x hx0 hxp
              constructor
              · rw [h1]; exact (hns' x hx0).1
              · by_cases h2 : σ' x = p
                · rw [h1, h2, hσp]; exact Ne.symm hx0
                · have hσ'x0 : σ' x ≠ 0 := by
                    intro h; exact hx0 (σ'.injective (h.trans h0'.symm))
                  rw [h1, hσ_other (σ' x) hσ'x0 h2]
                  exact (hns' x hx0).2
        have h3 : σ (σ (σ 0)) ≠ 0 := by
          rw [hσ0, hσ_other j hj hpj.symm]
          intro h
          have hEq : σ' j = p := σ.injective (h.trans hσp.symm)
          exact hσ'jp hEq
        ⟨σ, hns, h3⟩
      left_inv := fun ⟨σ, hns, h3⟩ => by
        apply Subtype.ext
        dsimp only
        have h0' : (swap 0 (σ 0) * σ) 0 = 0 := by simp [Perm.mul_apply]
        rw [liftZero_restrictZero (swap 0 (σ 0) * σ) h0']
        refine Equiv.ext fun x => ?_
        simp
      right_inv := fun ⟨⟨j, hj⟩, ⟨τ, hτ⟩⟩ => by
        dsimp only
        let σ' := liftZero τ
        have h0' : σ' 0 = 0 := liftZero_zero τ
        let σ := swap 0 j * σ'
        have hσ0 : σ 0 = j := by simp [σ, Perm.mul_apply, h0']
        apply Prod.ext
        · apply Subtype.ext; exact hσ0
        · apply Subtype.ext
          refine Equiv.ext fun i => ?_
          apply Fin.succ_injective
          rw [restrictZero_succ]
          simp only [hσ0, σ, Perm.mul_apply, swap_apply_self, σ', liftZero_succ] }
  have hcard_nz : Fintype.card {j : Fin (n + 3) // j ≠ 0} = n + 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {j : Fin (n + 3) // j = 0} = 1 := Fintype.card_unique
    omega
  rw [Fintype.card_congr e, Fintype.card_prod, hcard_nz]
  rfl

private lemma D2_add_three (n : ℕ) :
    D2 (n + 3) = (n + 2) * D2 (n + 2) + (n + 2) * (n + 1) * D2 n := by
  classical
  let e : {σ : Perm (Fin (n + 3)) // NoShortCycle σ} ≃
      {σ : Perm (Fin (n + 3)) // NoShortCycle σ ∧ σ (σ (σ 0)) ≠ 0} ⊕
        {σ : Perm (Fin (n + 3)) // NoShortCycle σ ∧ σ (σ (σ 0)) = 0} :=
    { toFun := fun ⟨σ, h⟩ =>
        if h3 : σ (σ (σ 0)) = 0 then Sum.inr ⟨σ, h, h3⟩
        else Sum.inl ⟨σ, h, h3⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨σ, h, _⟩ => ⟨σ, h⟩
        | Sum.inr ⟨σ, h, _⟩ => ⟨σ, h⟩
      left_inv := fun ⟨σ, h⟩ => by by_cases h3 : σ (σ (σ 0)) = 0 <;> simp [h3]
      right_inv := fun s => by
        cases s with
        | inl p =>
          rcases p with ⟨σ, h, h3⟩
          simp [h3]
        | inr p =>
          rcases p with ⟨σ, h, h3⟩
          simp [h3] }
  change Fintype.card {σ : Perm (Fin (n + 3)) // NoShortCycle σ} = _
  rw [Fintype.card_congr e, Fintype.card_sum, card_noShortCycle_longCycle,
    card_noShortCycle_threeCycle]

private lemma D2_zero : D2 0 = 1 := by
  unfold D2
  exact @Fintype.card_unique _
    { default := ⟨1, fun x => Fin.elim0 x⟩
      uniq := fun ⟨σ, _⟩ => Subtype.ext (Equiv.ext fun x => Fin.elim0 x) } _

private lemma D2_one : D2 1 = 0 := by
  unfold D2
  exact @Fintype.card_eq_zero _ _ ⟨fun ⟨σ, h⟩ => (h 0).1 (Subsingleton.elim _ _)⟩

private lemma D2_two : D2 2 = 0 := by
  unfold D2
  refine @Fintype.card_eq_zero _ _ ⟨fun ⟨σ, h⟩ => ?_⟩
  have h01 : σ 0 = 1 := by
    have hlt := (σ 0).2
    have hne : (σ 0).1 ≠ 0 := fun h' => (h 0).1 (Fin.ext h')
    apply Fin.ext
    omega
  have h10 : σ 1 = 0 := by
    have hlt := (σ 1).2
    have hne : (σ 1).1 ≠ 1 := fun h' => (h 1).1 (Fin.ext h')
    apply Fin.ext
    omega
  exact (h 0).2 (by rw [h01, h10])

private lemma D2_lower_bound :
    ∀ n : ℕ, 3 ≤ n → n.factorial ≤ 5 * D2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 3 =>
      have h3 : D2 3 = 2 := by rw [D2_add_three 0, D2_two, D2_zero]
      norm_num [h3, Nat.factorial]
    | 4 =>
      have h3 : D2 3 = 2 := by rw [D2_add_three 0, D2_two, D2_zero]
      have h4 : D2 4 = 6 := by rw [D2_add_three 1, h3, D2_one]
      norm_num [h4, Nat.factorial]
    | 5 =>
      have h3 : D2 3 = 2 := by rw [D2_add_three 0, D2_two, D2_zero]
      have h4 : D2 4 = 6 := by rw [D2_add_three 1, h3, D2_one]
      have h5 : D2 5 = 24 := by rw [D2_add_three 2, h4, D2_two]
      norm_num [h5, Nat.factorial]
    | m + 6 =>
      have hm0 := ih (m + 3) (by omega) (by omega)
      have hm2 := ih (m + 5) (by omega) (by omega)
      have hrec : D2 (m + 6) = (m + 5) * D2 (m + 5) + (m + 5) * (m + 4) * D2 (m + 3) :=
        D2_add_three (m + 3)
      have hfac : (m + 6).factorial =
          (m + 5) * (m + 5).factorial + (m + 5) * (m + 4) * (m + 3).factorial := by
        rw [Nat.factorial_succ (m + 5), Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3)]
        ring
      calc (m + 6).factorial
          = (m + 5) * (m + 5).factorial + (m + 5) * (m + 4) * (m + 3).factorial := hfac
        _ ≤ (m + 5) * (5 * D2 (m + 5)) + (m + 5) * (m + 4) * (5 * D2 (m + 3)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hm2) (Nat.mul_le_mul_left _ hm0)
        _ = 5 * D2 (m + 6) := by rw [hrec]; ring

end OMA.Green87Base

theorem OMA.solution : OMA.R_Green87_green_87_decreasing_R1.H1 := by
  open Filter Topology OMA.Green87Base in
  intro p hp
  have hp0 : p 0 = 1 := by
    have h0 : Tendsto (fun n : ℕ => Green87.i n 0) atTop (𝓝 1) := by
      simp only [i_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hp 0) h0
  have hp1_le : p 1 ≤ 2 / 3 := by
    have hev : ∀ᶠ n : ℕ in atTop, Green87.i n 1 ≤ 2 / 3 := by
      refine eventually_atTop.mpr ⟨3, fun n hn => ?_⟩
      have h1 := one_sub_i_one n
      have hlb : (n.factorial : ℝ) ≤ 3 * (numDerangements n : ℝ) := by
        exact_mod_cast (numDerangements_bounds n hn).1
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hdiv : (1 : ℝ) / 3 ≤ (numDerangements n : ℝ) / (n.factorial : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hpos]
        linarith
      linarith
    exact le_of_tendsto (hp 1) hev
  have hp2_le : p 2 ≤ p 1 - 1 / 40 := by
    have hshift1 : Tendsto (fun n : ℕ => Green87.i (n + 1) 1) atTop (𝓝 (p 1)) :=
      (hp 1).comp (tendsto_add_atTop_nat 1)
    have hshift2 : Tendsto (fun n : ℕ => Green87.i (n + 1) 2) atTop (𝓝 (p 2)) :=
      (hp 2).comp (tendsto_add_atTop_nat 1)
    have hdiff : Tendsto (fun n : ℕ => Green87.i (n + 1) 1 - Green87.i (n + 1) 2) atTop
        (𝓝 (p 1 - p 2)) := hshift1.sub hshift2
    have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / 40 ≤ Green87.i (n + 1) 1 - Green87.i (n + 1) 2 := by
      refine eventually_atTop.mpr ⟨3, fun n hn => ?_⟩
      have h1 := one_sub_i_one (n + 1)
      have h2 := one_sub_i_two n
      have hub : 8 * (numDerangements (n + 1) : ℝ) ≤ 3 * ((n + 1).factorial : ℝ) := by
        exact_mod_cast (numDerangements_bounds (n + 1) (by omega)).2
      have hlb1 : ((n + 1).factorial : ℝ) ≤ 5 * (D2 (n + 1) : ℝ) := by
        exact_mod_cast D2_lower_bound (n + 1) (by omega)
      have hlb0 : (n.factorial : ℝ) ≤ 5 * (D2 n : ℝ) := by
        exact_mod_cast D2_lower_bound n hn
      have hpos1 : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
      have hpos0 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hd1 : (numDerangements (n + 1) : ℝ) / ((n + 1).factorial : ℝ) ≤ 3 / 8 := by
        rw [div_le_div_iff₀ hpos1 (by norm_num)]
        linarith
      have ha1 : (1 : ℝ) / 5 ≤ (D2 (n + 1) : ℝ) / ((n + 1).factorial : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hpos1]
        linarith
      have ha0 : (1 : ℝ) / 5 ≤ (D2 n : ℝ) / (n.factorial : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hpos0]
        linarith
      linarith
    have hlim : (1 : ℝ) / 40 ≤ p 1 - p 2 := ge_of_tendsto hdiff hev
    linarith
  constructor <;> linarith
