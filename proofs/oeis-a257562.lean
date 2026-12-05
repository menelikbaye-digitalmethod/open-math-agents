import OMAStatements.S_oeis_a257562

/-!
The insertion and kernel recurrences are those of Paul Zinn-Justin,
*`q`-Difference Equations for two classes of Pattern Avoiding Permutations*,
arXiv:2608.09078v2, Sections 2 and 3. Signs of the finite continuants can also
be used to count zeros of the denominator in the open unit interval.
-/

open scoped BigOperators Topology
open Filter Set

noncomputable section

namespace A257562Proof

open OMA.S_oeis_a257562

private def forbiddenTriple {α : Type*} [LT α] (u v w : α) : Prop :=
  (u < v ∧ v < w) ∨ (w < u ∧ u < v) ∨ (v < w ∧ w < u)

private def forbiddenQuad {α : Type*} [LT α] (x u v w : α) : Prop :=
  u < x ∧ v < x ∧ w < x ∧ forbiddenTriple u v w

private def avoids {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ forbiddenQuad (σ i) (σ j) (σ k) (σ l)

private def suffixOK {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : ℕ) : Prop :=
  ∀ i j k : Fin n, b ≤ i.val → i < j → j < k → ¬ forbiddenTriple (σ i) (σ j) (σ k)

private theorem avoids_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    avoids σ ↔ occ σ ![4,1,2,3] = 0 ∧ occ σ ![4,2,3,1] = 0 ∧ occ σ ![4,3,1,2] = 0 := by
  have h₁ (x : Fin 4 → Fin n) :
      (∀ i j, σ (x i) < σ (x j) ↔ (![4,1,2,3] : Fin 4 → ℕ) i < ![4,1,2,3] j) ↔
      σ (x 1) < σ (x 2) ∧ σ (x 2) < σ (x 3) ∧ σ (x 3) < σ (x 0) := by
    constructor
    · intro h
      exact ⟨(h 1 2).2 (by decide), (h 2 3).2 (by decide), (h 3 0).2 (by decide)⟩
    · rintro ⟨ha,hb,hc⟩ i j
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue] <;> omega
  have h₂ (x : Fin 4 → Fin n) :
      (∀ i j, σ (x i) < σ (x j) ↔ (![4,2,3,1] : Fin 4 → ℕ) i < ![4,2,3,1] j) ↔
      σ (x 3) < σ (x 1) ∧ σ (x 1) < σ (x 2) ∧ σ (x 2) < σ (x 0) := by
    constructor
    · intro h
      exact ⟨(h 3 1).2 (by decide), (h 1 2).2 (by decide), (h 2 0).2 (by decide)⟩
    · rintro ⟨ha,hb,hc⟩ i j
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue] <;> omega
  have h₃ (x : Fin 4 → Fin n) :
      (∀ i j, σ (x i) < σ (x j) ↔ (![4,3,1,2] : Fin 4 → ℕ) i < ![4,3,1,2] j) ↔
      σ (x 2) < σ (x 3) ∧ σ (x 3) < σ (x 1) ∧ σ (x 1) < σ (x 0) := by
    constructor
    · intro h
      exact ⟨(h 2 3).2 (by decide), (h 3 1).2 (by decide), (h 1 0).2 (by decide)⟩
    · rintro ⟨ha,hb,hc⟩ i j
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue] <;> omega
  have ho (x : Fin 4 → Fin n) :
      (∀ i j, i < j → x i < x j) ↔ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 := by
    constructor
    · intro h
      exact ⟨h 0 1 (by decide), h 1 2 (by decide), h 2 3 (by decide)⟩
    · rintro ⟨ha,hb,hc⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Fin.isValue] <;> omega
  simp only [occ, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
    ho, h₁, h₂, h₃, avoids, forbiddenQuad, forbiddenTriple]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
      rcases hx with ⟨⟨ha,hb,hc⟩,hd,he,hf⟩ <;>
      have hn := h _ _ _ _ ha hb hc <;> push Not at hn <;> omega
  · rintro ⟨h₁,h₂,h₃⟩ i j k l hi hj hk hq
    have H₁ := @h₁ ![i,j,k,l]
    have H₂ := @h₂ ![i,j,k,l]
    have H₃ := @h₃ ![i,j,k,l]
    simp at H₁ H₂ H₃
    rcases hq with ⟨hji,hki,hli,h | h | h⟩ <;> omega

private theorem term_zero : a 0 = 1 := by decide

private def insertMax {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' p).trans (σ.optionCongr.trans (finSuccEquiv' (Fin.last n)).symm)

@[simp] private theorem insertMax_at {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    insertMax p σ p = Fin.last n := by simp [insertMax]

@[simp] private theorem insertMax_old {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    insertMax p σ (p.succAbove i) = (σ i).castSucc := by simp [insertMax]

private theorem insertMax_injective {n : ℕ} :
    Function.Injective (fun x : Fin (n+1) × Equiv.Perm (Fin n) => insertMax x.1 x.2) := by
  rintro ⟨p,σ⟩ ⟨q,τ⟩ h
  have hpq : p = q := (insertMax q τ).injective (by simpa using congrArg (fun e => e p) h.symm)
  subst q
  congr 1
  ext i
  exact congrArg Fin.val (Fin.castSucc_injective _ (by simpa using congrArg (fun e => e (p.succAbove i)) h))

private theorem insertMax_surjective {n : ℕ} :
    Function.Surjective (fun x : Fin (n+1) × Equiv.Perm (Fin n) => insertMax x.1 x.2) := by
  intro θ
  let p := θ.symm (Fin.last n)
  have hp : θ p = Fin.last n := θ.apply_symm_apply _
  let e := (finSuccEquiv' p).symm.trans (θ.trans (finSuccEquiv' (Fin.last n)))
  have he : e none = none := by simp [e, hp]
  refine ⟨(p, e.removeNone), ?_⟩
  apply Equiv.ext
  refine Fin.succAboveCases p ?_ fun i => ?_
  · simp [hp]
  · change insertMax p e.removeNone (p.succAbove i) = θ (p.succAbove i)
    have hsome : ∃ j, e (some i) = some j := by
      cases hj : e (some i) with
      | none => exact (Option.some_ne_none i (e.injective (hj.trans he.symm))).elim
      | some j => exact ⟨j,rfl⟩
    have hi := e.removeNone_some hsome
    have hi' := congrArg (finSuccEquiv' (Fin.last n)).symm hi
    simpa [e] using hi'

private theorem insertMax_avoids {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    avoids (insertMax p σ) ↔ avoids σ ∧ suffixOK σ p.val := by
  have htop (i : Fin n) : (σ i).castSucc < Fin.last n := Fin.castSucc_lt_last _
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j k l hi hj hk
      simpa only [insertMax_old, forbiddenQuad, forbiddenTriple, Fin.castSucc_lt_castSucc_iff] using
        h (p.succAbove i) (p.succAbove j) (p.succAbove k) (p.succAbove l)
          ((Fin.strictMono_succAbove p) hi) ((Fin.strictMono_succAbove p) hj) ((Fin.strictMono_succAbove p) hk)
    · intro i j k hi hj hk
      have hp : p < p.succAbove i := (Fin.lt_succAbove_iff_le_castSucc _ _).2 hi
      simpa only [insertMax_at, insertMax_old, forbiddenQuad, forbiddenTriple,
        Fin.castSucc_lt_castSucc_iff, htop, true_and] using
        h p (p.succAbove i) (p.succAbove j) (p.succAbove k)
          hp ((Fin.strictMono_succAbove p) hj) ((Fin.strictMono_succAbove p) hk)
  · rintro ⟨hσ,hs⟩ i j k l hi hj hk hbad
    have hjp : j ≠ p := by
      rintro rfl
      exact (not_lt_of_ge (Fin.le_last _)) (by simpa using hbad.1)
    have hkp : k ≠ p := by
      rintro rfl
      exact (not_lt_of_ge (Fin.le_last _)) (by simpa using hbad.2.1)
    have hlp : l ≠ p := by
      rintro rfl
      exact (not_lt_of_ge (Fin.le_last _)) (by simpa using hbad.2.2.1)
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hkp
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hlp
    rw [Fin.succAbove_lt_succAbove_iff] at hj hk
    by_cases hip : i = p
    · subst i
      have h := hs j k l ((Fin.lt_succAbove_iff_le_castSucc _ _).mp hi) hj hk
      exact h (by simpa only [insertMax_old, forbiddenTriple, Fin.castSucc_lt_castSucc_iff] using hbad.2.2.2)
    · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip
      rw [Fin.succAbove_lt_succAbove_iff] at hi
      apply hσ i j k l hi hj hk
      simpa only [insertMax_old, forbiddenQuad, forbiddenTriple, Fin.castSucc_lt_castSucc_iff] using hbad

/-- The suffix consists of two decreasing blocks, with every value in the first
block smaller than every value in the second block. The second block is nonempty. -/
private def blocks {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : ℕ) (m : Fin n) : Prop :=
  s ≤ m.val ∧
  (∀ i j : Fin n, s ≤ i.val → i < j → j < m → σ j < σ i) ∧
  (∀ i j : Fin n, m ≤ i → i < j → σ j < σ i) ∧
  (∀ i j : Fin n, s ≤ i.val → i < m → m ≤ j → σ i < σ j)

private theorem suffixOK_of_blocks {n : ℕ} {σ : Equiv.Perm (Fin n)} {s : ℕ} {m : Fin n}
    (hb : blocks σ s m) : suffixOK σ s := by
  obtain ⟨hs,hpre,hpost,hcross⟩ := hb
  intro i j k hi hij hjk hbad
  obtain hik := hij.trans hjk
  have hj : s ≤ j.val := hi.trans (Fin.le_iff_val_le_val.mp hij.le)
  rcases le_or_gt m i with hm | hm
  · have H₁ := hpost i j hm hij
    have H₂ := hpost j k (hm.trans hij.le) hjk
    simp only [forbiddenTriple] at hbad
    omega
  · rcases le_or_gt m j with hm' | hm'
    · have H₁ := hcross i j hi hm hm'
      have H₂ := hcross i k hi hm (hm'.trans hjk.le)
      have H₃ := hpost j k hm' hjk
      simp only [forbiddenTriple] at hbad
      omega
    · rcases le_or_gt m k with hm'' | hm''
      · have H₁ := hpre i j hi hij hm'
        have H₂ := hcross i k hi hm hm''
        have H₃ := hcross j k hj hm' hm''
        simp only [forbiddenTriple] at hbad
        omega
      · have H₁ := hpre i j hi hij hm'
        have H₂ := hpre j k hj hjk hm''
        simp only [forbiddenTriple] at hbad
        omega

private theorem blocks_of_suffixOK_of_peak {n : ℕ} {σ : Equiv.Perm (Fin n)} {s : ℕ} {m : Fin n}
    (hs : s ≤ m.val) (hb : suffixOK σ s) (hm : ∀ i : Fin n, s ≤ i.val → σ i ≤ σ m) :
    blocks σ s m := by
  have hlt (i : Fin n) (hi : s ≤ i.val) (hne : i ≠ m) : σ i < σ m :=
    lt_of_le_of_ne (hm i hi) (fun h => hne (σ.injective h))
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro i j hi hij hjm
    have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hb i j m hi hij hjm (Or.inl ⟨h,hlt j (hi.trans (Fin.le_iff_val_le_val.mp hij.le)) hjm.ne⟩)).elim
    · exact h
  · intro i j hmi hij
    have hjm : m < j := hmi.trans_lt hij
    rcases eq_or_lt_of_le hmi with rfl | hmi
    · exact hlt j (hs.trans (Fin.le_iff_val_le_val.mp hjm.le)) hjm.ne'
    · have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hb m i j hs hmi hij (Or.inr (Or.inr
          ⟨h,hlt j (hs.trans (Fin.le_iff_val_le_val.mp hjm.le)) hjm.ne'⟩))).elim
      · exact h
  · intro i j hi him hmj
    rcases eq_or_lt_of_le hmj with rfl | hmj
    · exact hlt i hi him.ne
    · have hne : σ i ≠ σ j := fun h => (him.trans hmj).ne (σ.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exact (hb i m j hi him hmj (Or.inr (Or.inl ⟨h,hlt i hi him.ne⟩))).elim

private theorem blocks_peak {n : ℕ} {σ : Equiv.Perm (Fin n)} {s : ℕ} {m : Fin n}
    (hb : blocks σ s m) (i : Fin n) (hi : s ≤ i.val) : σ i ≤ σ m := by
  rcases lt_trichotomy i m with h | rfl | h
  · exact (hb.2.2.2 i m hi h le_rfl).le
  · rfl
  · exact (hb.2.2.1 m i le_rfl h).le

private theorem suffixOK_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) : Monotone (suffixOK σ) := by
  intro s t hst hs i j k hi hij hjk
  exact hs i j k (hst.trans hi) hij hjk

private theorem suffixOK_last {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : suffixOK σ n := by
  intro i j k hi hij hjk
  exfalso
  have := i.isLt
  have := k.isLt
  omega

private def suffixStart {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : ℕ :=
  by classical exact Nat.find ⟨n, suffixOK_last σ⟩

private theorem suffixOK_iff {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (s : ℕ) :
    suffixOK σ s ↔ suffixStart σ ≤ s := by
  classical
  unfold suffixStart
  constructor
  · exact Nat.find_min' (p := suffixOK σ) _
  · exact fun h => suffixOK_mono σ h (Nat.find_spec (p := suffixOK σ) _)

private theorem suffixStart_le {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : suffixStart σ ≤ n :=
  (suffixOK_iff σ n).mp (suffixOK_last σ)

private theorem suffix_peak_exists {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    ∃ m : Fin (n+1), blocks σ (suffixStart σ) m := by
  classical
  let S := Finset.univ.filter (fun i : Fin (n+1) => suffixStart σ ≤ i.val)
  have hlast : Fin.last n ∈ S := by simp [S, suffixStart_le]
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun i => σ i) ⟨_, hlast⟩
  have hs : suffixStart σ ≤ m.val := (Finset.mem_filter.mp hm).2
  exact ⟨m, blocks_of_suffixOK_of_peak hs ((suffixOK_iff σ _).mpr le_rfl)
    (fun i hi => hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))⟩

private def suffixPeak {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) := (suffix_peak_exists σ).choose

private def state {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : ℕ × ℕ :=
  (n - (suffixPeak σ).val, (suffixPeak σ).val - suffixStart σ)

private theorem state_sum {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    (state σ).1 + (state σ).2 = n - suffixStart σ := by
  have hm := (suffix_peak_exists σ).choose_spec.1
  change suffixStart σ ≤ (suffixPeak σ).val at hm
  have hh := (suffixPeak σ).isLt
  dsimp [state]
  omega

private def scale (t : ℂ) : ℂ := (1 + t) * (1 - t)^2

private def numerator (s : Bool) : ℕ → ℂ → ℂ
  | 0, t => if s then -(1 + t) else 1
  | 1, t => if s then -(1 + t) * (1 - t - t^2 + t^3 - t^4)
      else 1 - 2*t + t^3 - t^4
  | k + 2, t => (scale t - t^(2*k+3)*(1+t^3)) * numerator s (k+1) t -
      t^(4*k+7) * numerator s k t

private def continuant (s : Bool) (k : ℕ) (t : ℂ) : ℂ := numerator s k t / scale t ^ k

private theorem analytic_numerator (s : Bool) (k : ℕ) (t : ℂ) :
    AnalyticAt ℂ (numerator s k) t := by
  induction k using Nat.twoStepInduction with
  | zero => cases s <;> simp only [numerator, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  | one => cases s <;> simp only [numerator, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  | more k hk hk' =>
    simp only [numerator, scale]
    fun_prop

private theorem scale_ne {t : ℂ} (ht : ‖t‖ < 1) : scale t ≠ 0 := by
  have h₁ : 1 + t ≠ 0 := by
    intro h
    have : t = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at ht
    exact (lt_irrefl _ ht)
  have h₂ : 1 - t ≠ 0 := by
    intro h
    have : t = 1 := by linear_combination -h
    rw [this, norm_one] at ht
    exact (lt_irrefl _ ht)
  exact mul_ne_zero h₁ (pow_ne_zero _ h₂)

private theorem analytic_continuant (s : Bool) (k : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    AnalyticAt ℂ (continuant s k) t := by
  have hscale : AnalyticAt ℂ scale t := by unfold scale; fun_prop
  exact (analytic_numerator s k t).div (hscale.pow k) (pow_ne_zero _ (scale_ne ht))

private def stepDiag (k : ℕ) (t : ℂ) := 1 - t^(2*k+3)*(1+t^3) / scale t
private def stepOff (k : ℕ) (t : ℂ) := t^(4*k+7) / scale t^2

private theorem continuant_succ (s : Bool) (k : ℕ) {t : ℂ} (h : scale t ≠ 0) :
    continuant s (k+2) t = stepDiag k t * continuant s (k+1) t -
      stepOff k t * continuant s k t := by
  simp only [continuant, numerator, stepDiag, stepOff, pow_succ _ (k+1), pow_succ _ k]
  field_simp [h]

private theorem numerator_at_one (k : ℕ) : numerator false k 1 = (-1 : ℂ)^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [numerator]
  | one => norm_num [numerator]
  | more k hk hk' =>
    simp only [numerator, hk, hk', one_pow, scale]
    rw [pow_succ (-1 : ℂ) (k+1), pow_succ (-1 : ℂ) k]
    ring

private theorem step_difference_bound {X : ℕ → ℂ} {A B : ℕ → ℂ}
    (hX : ∀ k, X (k+2) = A k * X (k+1) - B k * X k) (k : ℕ) :
    ‖X (k+2) - X (k+1)‖ ≤ (‖A k - 1‖ + ‖B k‖) * max ‖X (k+1)‖ ‖X k‖ := by
  rw [hX k, show A k * X (k+1) - B k * X k - X (k+1) =
      (A k - 1) * X (k+1) - B k * X k by ring]
  calc
    _ ≤ ‖(A k - 1) * X (k+1)‖ + ‖B k * X k‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

private theorem step_bound {X : ℕ → ℂ} {A B : ℕ → ℂ} {u : ℕ → ℝ}
    (hX : ∀ k, X (k+2) = A k * X (k+1) - B k * X k)
    (hu : ∀ k, ‖A k - 1‖ + ‖B k‖ ≤ u k) (M : ℝ)
    (hM : max ‖X 1‖ ‖X 0‖ ≤ M) (k : ℕ) :
    max ‖X (k+1)‖ ‖X k‖ ≤ M * Real.exp (∑ j ∈ Finset.range k, u j) := by
  have hu₀ (j : ℕ) : 0 ≤ u j := (by positivity : 0 ≤ ‖A j - 1‖ + ‖B j‖).trans (hu j)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans ((le_max_left _ _).trans hM)
  induction k with
  | zero => simpa using hM
  | succ k ih =>
    let m := max ‖X (k+1)‖ ‖X k‖
    have hm : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
    have hd := (step_difference_bound hX k).trans (mul_le_mul_of_nonneg_right (hu k) hm)
    have hn : ‖X (k+2)‖ ≤ ‖X (k+2) - X (k+1)‖ + ‖X (k+1)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (X (k+2) - X (k+1)) (X (k+1))
    calc
      _ ≤ (1 + u k) * m := by
        rw [max_le_iff, add_mul, one_mul]
        have hle : ‖X (k+1)‖ ≤ m := le_max_left _ _
        change ‖X (k+2) - X (k+1)‖ ≤ u k * m at hd
        exact ⟨by linarith, hle.trans (le_add_of_nonneg_right (mul_nonneg (hu₀ k) hm))⟩
      _ ≤ (1 + u k) * (M * Real.exp (∑ j ∈ Finset.range k, u j)) := mul_le_mul_of_nonneg_left ih (by linarith [hu₀ k])
      _ ≤ Real.exp (u k) * (M * Real.exp (∑ j ∈ Finset.range k, u j)) := by
        gcongr
        linarith [Real.add_one_le_exp (u k)]
      _ = _ := by rw [Finset.sum_range_succ, Real.exp_add]; ring

private theorem norm_scale_lower {r : ℝ} (hr' : r < 1)
    {t : ℂ} (ht : ‖t‖ ≤ r) : (1-r)^3 ≤ ‖scale t‖ := by
  have h₁ : 1 - r ≤ ‖1 + t‖ := by
    have := norm_add_le (1+t) (-t)
    rw [add_neg_cancel_right, norm_one, norm_neg] at this
    linarith
  have h₂ : 1 - r ≤ ‖1 - t‖ := by
    have := norm_add_le (1-t) t
    rw [sub_add_cancel, norm_one] at this
    linarith
  rw [scale, norm_mul, norm_pow, pow_succ' _ 2]
  gcongr

private def geometricBound (r : ℝ) (k : ℕ) : ℝ :=
  2 / (1-r)^3 * (r^2)^k + 1 / (1-r)^6 * (r^2)^k

private theorem geometricBound_nonneg {r : ℝ} (hr : r < 1) (k : ℕ) :
    0 ≤ geometricBound r k := by unfold geometricBound; positivity

private theorem summable_geometricBound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (geometricBound r) := by
  have h : Summable (fun k : ℕ => (r^2)^k) := summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith)
  exact (h.mul_left _).add (h.mul_left _)

private theorem step_geometricBound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {t : ℂ} (ht : ‖t‖ ≤ r) (k : ℕ) :
    ‖stepDiag k t - 1‖ + ‖stepOff k t‖ ≤ geometricBound r k := by
  have hs := norm_scale_lower hr' ht
  have hp (m : ℕ) (hm : 2*k ≤ m) : ‖t‖^m ≤ (r^2)^k := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) ht _).trans (pow_le_pow_of_le_one hr hr'.le hm)
  have h₁ : ‖1+t^3‖ ≤ 2 := by
    calc
      _ ≤ 1 + ‖t‖^3 := by simpa only [norm_one, Complex.norm_pow] using norm_add_le (1:ℂ) (t^(3:ℕ))
      _ ≤ 1 + 1 := by linarith [pow_le_one₀ (n := 3) (norm_nonneg t) (ht.trans hr'.le)]
      _ = 2 := by norm_num
  have h₂ : (1-r)^6 ≤ ‖scale t‖^2 := by
    rw [show (6:ℕ) = 3*2 by decide, pow_mul]
    gcongr
  have hp₁ := hp (2*k+3) (by omega)
  have hp₂ := hp (4*k+7) (by omega)
  have hrp : 0 < 1-r := sub_pos.mpr hr'
  have first : ‖t‖^(2*k+3) * ‖1+t^3‖ / ‖scale t‖ ≤ 2/(1-r)^3 * (r^2)^k := by
    rw [div_mul_eq_mul_div, mul_comm (2:ℝ) ((r^2)^k)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hp₁ h₁ (norm_nonneg _) (by positivity)) (norm_nonneg _) |>.trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hrp _) hs)
  have second : ‖t‖^(4*k+7) / ‖scale t‖^2 ≤ 1/(1-r)^6 * (r^2)^k := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_div_of_nonneg_right hp₂ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hrp _) h₂)
  simpa only [stepDiag, stepOff, sub_right_comm (1 : ℂ) _ 1, sub_self, zero_sub, norm_neg,
    norm_div, norm_mul, Complex.norm_pow, geometricBound] using add_le_add first second

private def limitContinuant (s : Bool) (t : ℂ) : ℂ :=
  continuant s 1 t + ∑' k : ℕ, (continuant s (k+2) t - continuant s (k+1) t)

private theorem uniformContinuant (s : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    TendstoUniformlyOn (continuant s) (limitContinuant s) atTop (Metric.closedBall 0 r) := by
  let K : Set ℂ := Metric.closedBall 0 r
  have hb (t : ℂ) (ht : t ∈ K) : ‖t‖ ≤ r := by simpa [K, Metric.mem_closedBall, dist_zero_right] using ht
  have hbounded : ∃ M : ℝ, ∀ t ∈ K, max ‖continuant s 1 t‖ ‖continuant s 0 t‖ ≤ M := by
    have hc (j : ℕ) : ContinuousOn (fun t => ‖continuant s j t‖) K := fun t ht =>
      (analytic_continuant s j ((hb t ht).trans_lt hr')).continuousAt.norm.continuousWithinAt
    have hcomp : IsCompact K := isCompact_closedBall _ _
    exact (hcomp.bddAbove_image (hc 1 |>.sup (hc 0))).imp fun M hM t ht => hM (mem_image_of_mem _ ht)
  obtain ⟨M, hM⟩ := hbounded
  let u := geometricBound r
  have hu : Summable u := summable_geometricBound hr hr'
  have hu₀ : ∀ k, 0 ≤ u k := geometricBound_nonneg hr'
  let C := M * Real.exp (∑' j, u j)
  have hbound (k : ℕ) (t : ℂ) (ht : t ∈ K) :
      ‖continuant s (k+2) t - continuant s (k+1) t‖ ≤ C * u k := by
    have hstep : ∀ j, continuant s (j+2) t = stepDiag j t * continuant s (j+1) t -
        stepOff j t * continuant s j t :=
      fun j => continuant_succ s j (scale_ne ((hb t ht).trans_lt hr'))
    have hgeom := step_geometricBound hr hr' (hb t ht)
    have hmax := step_bound (X := fun j => continuant s j t) hstep hgeom M (hM t ht) k
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans ((le_max_left _ _).trans (hM t ht))
    have hmax' : max ‖continuant s (k+1) t‖ ‖continuant s k t‖ ≤ C := hmax.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (hu.sum_le_tsum _ (fun j _ => hu₀ j))) hM₀)
    rw [mul_comm C]
    exact (step_difference_bound (X := fun j => continuant s j t) hstep k).trans
      (mul_le_mul (hgeom k) hmax' ((norm_nonneg _).trans (le_max_left _ _)) (hu₀ k))
  have H := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat (hu.mul_left C) hbound)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (H ε hε)
  refine eventually_atTop.mpr ⟨N+1, fun k hk t ht => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have hd := hN j (by omega) t ht
  have heq : ∑ i ∈ Finset.range j, (continuant s (i+2) t - continuant s (i+1) t) =
      continuant s (j+1) t - continuant s 1 t := Finset.sum_range_sub (fun i => continuant s (i+1) t) j
  rw [dist_eq_norm, heq] at hd
  rw [dist_eq_norm, limitContinuant]
  convert hd using 2
  abel

private theorem analytic_limit (s : Bool) :
    AnalyticOnNhd ℂ (limitContinuant s) (Metric.ball 0 1) := by
  have hloc : TendstoLocallyUniformlyOn (continuant s) (limitContinuant s) atTop (Metric.ball 0 1) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε t ht
    have ht' : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    obtain ⟨r, hr, hr'⟩ := exists_between ht'
    refine ⟨Metric.closedBall 0 r, mem_nhdsWithin_of_mem_nhds ?_,
      Metric.tendstoUniformlyOn_iff.mp (uniformContinuant s ((norm_nonneg _).trans hr.le) hr') ε hε⟩
    exact Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hr)
  refine (hloc.differentiableOn (Eventually.of_forall fun j t ht => ?_) Metric.isOpen_ball)
    |>.analyticOnNhd Metric.isOpen_ball
  exact (analytic_continuant s j (by simpa [Metric.mem_ball, dist_zero_right] using ht)).differentiableAt.differentiableWithinAt

private def realContinuant (k : ℕ) (t : ℝ) := (continuant false k (t : ℂ)).re

private theorem realContinuant_zero (t : ℝ) : realContinuant 0 t = 1 := by
  simp [realContinuant, continuant, numerator]

private theorem realContinuant_step {k : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    realContinuant (k+2) t =
      (1 - t^(2*k+3)*(1+t^3) / ((1+t)*(1-t)^2)) * realContinuant (k+1) t -
      (t^(4*k+7) / ((1+t)*(1-t)^2)^2) * realContinuant k t := by
  have hn : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
  rw [realContinuant, continuant_succ false k (scale_ne hn)]
  have hd : stepDiag k (t : ℂ) = ((1 - t^(2*k+3)*(1+t^3) / ((1+t)*(1-t)^2) : ℝ) : ℂ) := by
    push_cast
    rfl
  have ho : stepOff k (t : ℂ) = ((t^(4*k+7) / ((1+t)*(1-t)^2)^2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hd, ho, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rfl

private theorem realContinuant_continuous (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (realContinuant k) t := by
  have hn : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
  exact Complex.continuous_re.continuousAt.comp <|
    (analytic_continuant false k hn).continuousAt.comp Complex.continuous_ofReal.continuousAt

private def signChange (x y : ℝ) : ℕ := if (0 ≤ x ↔ 0 ≤ y) then 0 else 1

private def variations (x : ℕ → ℝ) (N : ℕ) : ℕ := ∑ k ∈ Finset.range N, signChange (x k) (x (k+1))

private theorem variations_succ (x : ℕ → ℝ) (N : ℕ) :
    variations x (N+1) = variations x N + signChange (x N) (x (N+1)) :=
  Finset.sum_range_succ _ _

private theorem variations_mono (x : ℕ → ℝ) : Monotone (variations x) :=
  monotone_nat_of_le_succ fun N => by rw [variations_succ]; omega

private theorem opposite_at_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {k : ℕ}
    (hz : realContinuant (k+1) t = 0) (hn : realContinuant (k+2) t ≠ 0) :
    realContinuant k t ≠ 0 ∧ ¬ (0 ≤ realContinuant k t ↔ 0 ≤ realContinuant (k+2) t) := by
  have h := realContinuant_step (k := k) ht
  rw [hz, mul_zero, zero_sub, ← neg_mul] at h
  have hp : 0 < t^(4*k+7) / ((1+t)*(1-t)^2)^2 := by
    have := ht.1
    have := ht.2
    positivity
  rw [h] at hn ⊢
  have hk : realContinuant k t ≠ 0 := fun hzero => hn (by rw [hzero, mul_zero])
  refine ⟨hk, ?_⟩
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hpos' := mul_pos_of_neg_of_neg (neg_neg_of_pos hp) hneg
    exact fun H => (not_le_of_gt hneg) (H.mpr hpos'.le)
  · have hneg' := mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hpos
    exact fun H => (not_le_of_gt hneg') (H.mp hpos.le)

private theorem signChange_add_of_opposite {x z : ℝ}
    (h : ¬ (0 ≤ x ↔ 0 ≤ z)) (y : ℝ) : signChange x y + signChange y z = 1 := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z <;>
    simp_all [signChange, not_le_of_gt]

private theorem eventually_sign {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ u in 𝓝 t, (0 ≤ f u ↔ 0 ≤ f t) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hf.eventually_lt continuousAt_const h] with u hu
    simp [not_le_of_gt hu, not_le_of_gt h]
  · filter_upwards [continuousAt_const.eventually_lt hf h] with u hu
    simp [hu.le, h.le]

private theorem variations_locally_constant {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (N : ℕ) (hN : realContinuant N t ≠ 0) :
    ∀ᶠ u in 𝓝 t, variations (fun j => realContinuant j u) N =
      variations (fun j => realContinuant j t) N := by
  induction N using Nat.twoStepInduction with
  | zero => simp [variations]
  | one =>
    filter_upwards [eventually_sign (realContinuant_continuous 1 ht) hN] with u hu
    simp [variations, signChange, realContinuant_zero, hu]
  | more k ih ih' =>
    by_cases hz : realContinuant (k+1) t = 0
    · obtain ⟨hk, hopp⟩ := opposite_at_zero ht hz hN
      filter_upwards [ih hk, eventually_sign (realContinuant_continuous k ht) hk,
        eventually_sign (realContinuant_continuous (k+2) ht) hN] with u hu hk' hN'
      have hopu : ¬ (0 ≤ realContinuant k u ↔ 0 ≤ realContinuant (k+2) u) := by
        rwa [hk', hN']
      simp only [show k + 2 = (k+1)+1 by omega, variations_succ]
      change _ + _ + signChange _ (realContinuant (k+2) u) =
        _ + _ + signChange _ (realContinuant (k+2) t)
      rw [add_assoc, add_assoc, signChange_add_of_opposite hopu, signChange_add_of_opposite hopp, hu]
    · filter_upwards [ih' hz, eventually_sign (realContinuant_continuous (k+1) ht) hz,
        eventually_sign (realContinuant_continuous (k+2) ht) hN] with u hu hk hN'
      simp only [variations_succ _ (k+1), hu, signChange, hk, hN']

private theorem tendsto_continuant (s : Bool) {t : ℂ} (ht : ‖t‖ < 1) :
    Tendsto (fun k => continuant s k t) atTop (𝓝 (limitContinuant s t)) :=
  (uniformContinuant s (norm_nonneg t) ht).tendsto_at
    (by simp [Metric.mem_closedBall, dist_zero_right])

private theorem numerator_conj (s : Bool) (k : ℕ) (t : ℝ) :
    star (numerator s k (t : ℂ)) = numerator s k (t : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => cases s <;> simp [numerator]
  | one => cases s <;> simp [numerator]
  | more k hk hk' => simp [numerator, scale, hk, hk', mul_comm]

private theorem limit_im (s : Bool) {t : ℝ} (ht : ‖(t : ℂ)‖ < 1) :
    (limitContinuant s (t : ℂ)).im = 0 := by
  have h := Complex.continuous_im.continuousAt.tendsto.comp (tendsto_continuant s ht)
  have heq (k : ℕ) : (continuant s k (t : ℂ)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (continuant s k (t : ℂ)) = _
    simp [continuant, scale, numerator_conj]
  have h' : Tendsto (fun k => (continuant s k (t : ℂ)).im) atTop (𝓝 0) := by
    simpa only [heq] using tendsto_const_nhds
  exact tendsto_nhds_unique h h'

private def totalVariations (t : ℝ) : ℕ := ⨆ j, variations (fun i => realContinuant i t) j

private theorem total_eq_of_tail {t : ℝ} {N : ℕ} (h : ∀ j ≥ N,
    (0 ≤ realContinuant j t ↔ 0 ≤ realContinuant N t)) :
    totalVariations t = variations (fun i => realContinuant i t) N := by
  have htail : ∀ j ≥ N, variations (fun i => realContinuant i t) j =
      variations (fun i => realContinuant i t) N := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [variations_succ, ih]
      simp only [signChange, h j hj, h (j+1) (by omega), iff_self, if_true, add_zero]
  have hb (j : ℕ) : variations (fun i => realContinuant i t) j ≤
      variations (fun i => realContinuant i t) N := by
    rcases le_total j N with h' | h'
    · exact variations_mono _ h'
    · exact (htail j h').le
  exact le_antisymm (ciSup_le hb) (le_ciSup ⟨_, forall_mem_range.mpr hb⟩ N)

private theorem total_locally_constant {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hL : (limitContinuant false (t : ℂ)).re ≠ 0) :
    ∀ᶠ u in 𝓝 t, totalVariations u = totalVariations t := by
  let L : ℝ → ℝ := fun v => (limitContinuant false (v : ℂ)).re
  let ε := |L t| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr hL) (by norm_num)
  have ht' : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
  obtain ⟨r, hr, hr'⟩ := exists_between ht'
  have hc : ContinuousAt L t := Complex.continuous_re.continuousAt.comp <|
    (analytic_limit false t (by simpa [Metric.mem_ball, dist_zero_right] using ht')).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (uniformContinuant false ((norm_nonneg _).trans hr.le) hr') ε hε)
  have hnear : ∀ᶠ u : ℝ in 𝓝 t, ∀ j ≥ N, |realContinuant j u - L t| < 2*ε := by
    have hb : ∀ᶠ u : ℝ in 𝓝 t, ‖(u : ℂ)‖ < r :=
      (Complex.continuous_ofReal.continuousAt.norm).eventually_lt continuousAt_const hr
    have hcont : ∀ᶠ u in 𝓝 t, dist (L u) (L t) < ε := hc (Metric.ball_mem_nhds _ hε)
    filter_upwards [hb, hcont] with u hu hcu j hj
    have hj' := hN j hj (u : ℂ) (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.le)
    have hb' : |realContinuant j u - L u| < ε := by
      rw [dist_comm, dist_eq_norm] at hj'
      have hle : |realContinuant j u - L u| ≤ ‖continuant false j (u : ℂ) - limitContinuant false (u : ℂ)‖ :=
        by simpa only [realContinuant, L, Complex.sub_re] using
          Complex.abs_re_le_norm (continuant false j (u : ℂ) - limitContinuant false (u : ℂ))
      exact hle.trans_lt hj'
    rw [Real.dist_eq] at hcu
    calc
      _ = |(realContinuant j u - L u) + (L u - L t)| := by congr 1; ring
      _ ≤ |realContinuant j u - L u| + |L u - L t| := abs_add_le _ _
      _ < _ := by linarith
  have hsign (u : ℝ) (hu : ∀ j ≥ N, |realContinuant j u - L t| < 2*ε) (j : ℕ) (hj : N ≤ j) :
      (0 ≤ realContinuant j u ↔ 0 ≤ L t) ∧ realContinuant j u ≠ 0 := by
    have hb := abs_lt.mp (hu j hj)
    rcases lt_or_gt_of_ne (show L t ≠ 0 from hL) with h | h
    · have hneg : realContinuant j u < 0 := by dsimp [ε] at hb; rw [abs_of_neg h] at hb; linarith [hb.2]
      exact ⟨iff_of_false hneg.not_ge h.not_ge, hneg.ne⟩
    · have hpos : 0 < realContinuant j u := by dsimp [ε] at hb; rw [abs_of_pos h] at hb; linarith [hb.1]
      exact ⟨iff_of_true hpos.le h.le, hpos.ne'⟩
  have hat := mem_of_mem_nhds hnear
  have hsignN := (hsign t hat N le_rfl).2
  filter_upwards [hnear, variations_locally_constant ht N hsignN] with u hu hvar
  rw [total_eq_of_tail (fun j hj => (hsign u hu j hj).1.trans (hsign u hu N le_rfl).1.symm),
    total_eq_of_tail (fun j hj => (hsign t hat j hj).1.trans (hsign t hat N le_rfl).1.symm), hvar]

private theorem alternating_near_one (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ t ∈ Ioo c 1, variations (fun i => realContinuant i t) N = N := by
  let p (k : ℕ) (t : ℝ) := (numerator false k (t : ℂ)).re
  have hat (k : ℕ) : p k 1 = (-1 : ℝ)^k := by
    simp only [p, Complex.ofReal_one, numerator_at_one]
    norm_cast
  have he (k : ℕ) : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), (0 ≤ p k t ↔ 0 ≤ (-1 : ℝ)^k) := by
    rw [← hat]
    refine eventually_sign (Complex.continuous_re.continuousAt.comp ?_) (by simp [hat])
    exact (analytic_numerator false k ((1:ℝ):ℂ)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hall := (Finset.eventually_all (Finset.range (N+1))).2 (fun k _ => he k)
  have hgt : ∀ᶠ t in 𝓝 (1 : ℝ), c < t := lt_mem_nhds hc'
  have hwithin : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, hsign, ht, ht'⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and <|
    (hgt.filter_mono nhdsWithin_le_nhds).and hwithin).exists
  refine ⟨t, ⟨ht, ht'⟩, ?_⟩
  have hscale : 0 < (1+t)*(1-t)^2 := by
    have : 0 < t := hc.trans_lt ht
    have : 0 < 1-t := sub_pos.mpr ht'
    positivity
  have hsc : scale (t : ℂ) = (((1+t)*(1-t)^2 : ℝ) : ℂ) := by push_cast; rfl
  have hs (k : ℕ) (hk : k ≤ N) : 0 ≤ realContinuant k t ↔ 0 ≤ (-1 : ℝ)^k := by
    rw [realContinuant, continuant, hsc, ← Complex.ofReal_pow, Complex.div_ofReal_re,
      le_div_iff₀ (pow_pos hscale _), zero_mul]
    exact hsign k (Finset.mem_range.mpr (by omega))
  calc
    variations (fun i => realContinuant i t) N = ∑ _j ∈ Finset.range N, 1 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      change signChange (realContinuant j t) (realContinuant (j+1) t) = 1
      simp only [signChange, hs j (by omega), hs (j+1) (by omega), pow_succ, mul_neg_one]
      have hn : (-1 : ℝ)^j ≠ 0 := by positivity
      rcases lt_or_gt_of_ne hn with hn | hn
      · rw [if_neg (fun H => (not_le_of_gt hn) (H.mpr (neg_pos.mpr hn).le))]
      · rw [if_neg (fun H => (not_le_of_gt (neg_neg_of_pos hn)) (H.mp hn.le))]
    _ = _ := by simp

/-- The denominator has real zeros arbitrarily close to one. -/
private theorem denominator_zero_near_one {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ t ∈ Ioo c 1, limitContinuant false (t : ℂ) = 0 := by
  by_contra! h
  let J := Ioo c 1
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hl : IsLocallyConstant (fun x : J => totalVariations (x : ℝ)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    have hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hc.trans_lt x.property.1, x.property.2⟩
    have hn : ‖(x : ℝ)‖ < 1 := by
      simpa [Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
    have hr : (limitContinuant false ((x : ℝ) : ℂ)).re ≠ 0 := by
      intro hr
      apply h x x.property
      apply Complex.ext
      · simpa using hr
      · simpa only [Complex.zero_im] using limit_im false (t := (x : ℝ)) (by simpa using hn)
    exact continuous_subtype_val.continuousAt.eventually (total_locally_constant hx hr)
  have hx : (c+1)/2 ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hvar⟩ := alternating_near_one (totalVariations ((c+1)/2)+1) hc hc'
  have htot := hl.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨(c+1)/2, hx⟩
  change totalVariations t = totalVariations ((c+1)/2) at htot
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hc.trans_lt ht.1, ht.2⟩
  have hn : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht'.1] using ht'.2
  have hL : (limitContinuant false (t : ℂ)).re ≠ 0 := fun hzero =>
    h t ht (Complex.ext (by simpa using hzero) (by simpa using limit_im false hn))
  have hcvg := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_continuant false hn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcvg.eventually <|
    eventually_sign continuousAt_id hL)
  have htail (j : ℕ) (hj : N ≤ j) : 0 ≤ realContinuant j t ↔ 0 ≤ realContinuant N t :=
    (hN j hj).trans (hN N le_rfl).symm
  have hb : BddAbove (range (variations (fun i => realContinuant i t))) := by
    refine ⟨variations (fun i => realContinuant i t) N, forall_mem_range.mpr fun j => ?_⟩
    rcases le_total j N with hj | hj
    · exact variations_mono _ hj
    · have hs : ∀ k ≥ N, variations (fun i => realContinuant i t) k =
          variations (fun i => realContinuant i t) N := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ k hk ih =>
          rw [variations_succ, ih]
          simp only [signChange, htail k hk, htail (k+1) (by omega), iff_self, if_true, add_zero]
      exact (hs j hj).le
  have hle := le_ciSup hb (totalVariations ((c+1)/2)+1)
  rw [hvar] at hle
  change _ ≤ totalVariations t at hle
  omega

private theorem continuant_at_zero (s : Bool) (k : ℕ) :
    continuant s k 0 = if s then -1 else 1 := by
  cases s <;> induction k using Nat.twoStepInduction with
  | zero => norm_num [continuant, numerator, scale]
  | one => norm_num [continuant, numerator, scale]
  | more k hk hk' =>
    rw [continuant_succ _ _ (by norm_num [scale]), hk']
    simp [stepDiag, stepOff, scale, zero_pow (by omega : 2*k+3 ≠ 0), zero_pow (by omega : 4*k+7 ≠ 0)]

private theorem limit_at_zero (s : Bool) : limitContinuant s 0 = if s then -1 else 1 := by
  simp [limitContinuant, continuant_at_zero]

private def wronskian (k : ℕ) (t : ℂ) :=
  continuant false (k+1) t * continuant true k t -
  continuant true (k+1) t * continuant false k t

private theorem wronskian_ne {t : ℂ} (ht : ‖t‖ < 1) (ht₀ : t ≠ 0) (k : ℕ) :
    wronskian k t ≠ 0 := by
  have hs := scale_ne ht
  induction k with
  | zero =>
    have heq : wronskian 0 t = t / (1-t) := by
      have h₁ : 1-t ≠ 0 := fun h => hs (by simp [scale, h])
      simp only [wronskian, continuant, numerator, Bool.false_eq_true, if_false, if_true, pow_zero,
        div_one, scale]
      field_simp [h₁, show 1+t ≠ 0 from fun h => hs (by simp [scale,h])]
      ring
    rw [heq]
    exact div_ne_zero ht₀ (fun h => hs (by simp [scale, h]))
  | succ k ih =>
    have heq : wronskian (k+1) t = stepOff k t * wronskian k t := by
      unfold wronskian
      rw [continuant_succ false k hs, continuant_succ true k hs]
      ring
    rw [heq]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ ht₀) (pow_ne_zero _ hs)) ih

private theorem no_common_zero {t : ℂ} (ht : ‖t‖ < 1) (hR : limitContinuant false t = 0) :
    limitContinuant true t ≠ 0 := by
  have ht₀ : t ≠ 0 := by
    rintro rfl
    simp [limit_at_zero] at hR
  intro hS
  let r := ‖t‖
  let u := geometricBound r
  have hsum : Summable u := summable_geometricBound (norm_nonneg t) ht
  have hu₀ (k : ℕ) : 0 ≤ u k := geometricBound_nonneg ht k
  have htail : Tendsto (fun N => ∑' j, u (j+N)) atTop (𝓝 0) := tendsto_sum_nat_add u
  have hsmall : ContinuousAt (fun x : ℝ => Real.exp x * x) 0 := by fun_prop
  have hc := hsmall.tendsto.comp htail
  have hc' : Tendsto (fun N => Real.exp (∑' j, u (j+N)) * (∑' j, u (j+N))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hc
  obtain ⟨N, hN⟩ := (hc'.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  let R := fun k => continuant false k t
  let S := fun k => continuant true k t
  let W := wronskian N t
  let x := S N / W
  let y := -R N / W
  let X : ℕ → ℂ := fun j => x * R (j+N) + y * S (j+N)
  have hW : W ≠ 0 := wronskian_ne ht ht₀ N
  have hX₀ : X 0 = 0 := by
    dsimp [X, x, y]
    rw [zero_add]
    field_simp
    ring
  have hX₁ : X 1 = 1 := by
    dsimp [X, x, y]
    rw [add_comm 1 N]
    field_simp
    exact (by unfold W wronskian R S; ring)
  have hXstep (j : ℕ) : X (j+2) = stepDiag (j+N) t * X (j+1) - stepOff (j+N) t * X j := by
    dsimp [X, R, S]
    rw [show j+2+N = j+N+2 by omega, show j+1+N = j+N+1 by omega]
    rw [continuant_succ false _ (scale_ne ht), continuant_succ true _ (scale_ne ht)]
    ring
  let v (k : ℕ) := u (k+N)
  have hv : Summable v := (summable_nat_add_iff N).mpr hsum
  have hlim : Tendsto X atTop (𝓝 0) := by
    have h₁ := (tendsto_continuant false ht).comp (tendsto_add_atTop_nat N)
    have h₂ := (tendsto_continuant true ht).comp (tendsto_add_atTop_nat N)
    simpa [X, R, S, hR, hS, Function.comp_def] using (h₁.const_mul x).add (h₂.const_mul y)
  have hb (j : ℕ) : max ‖X (j+1)‖ ‖X j‖ ≤ Real.exp (∑' i, v i) := by
    have hb' := step_bound hXstep (fun k => step_geometricBound (norm_nonneg t) ht le_rfl (k+N))
      1 (by simp [hX₀,hX₁]) j
    simpa only [one_mul] using hb'.trans
      (by rw [one_mul]; exact Real.exp_le_exp.mpr (hv.sum_le_tsum _ (fun k _ => hu₀ (k+N))))
  have hd (j : ℕ) : dist (X (j+1)) (X ((j+1)+1)) ≤ Real.exp (∑' i, v i) * v j := by
    rw [dist_comm, dist_eq_norm, mul_comm, show j+1+1 = j+2 by omega]
    exact (step_difference_bound hXstep j).trans (mul_le_mul
      (step_geometricBound (norm_nonneg t) ht le_rfl (j+N)) (hb j)
      ((norm_nonneg _).trans (le_max_left _ _)) (hu₀ (j+N)))
  have hdist := dist_le_tsum_of_dist_le_of_tendsto₀ _ hd (hv.mul_left _) (hlim.comp (tendsto_add_atTop_nat 1))
  rw [tsum_mul_left] at hdist
  have hge : 1 ≤ Real.exp (∑' i, v i) * ∑' i, v i := by
    simpa only [Function.comp_apply, zero_add, hX₁, dist_zero_right, norm_one] using hdist
  exact (not_lt_of_ge hge) hN

private def unitDisc : Set ℂ := Metric.ball 0 1
private def parameter (t : ℂ) : ℂ := t / (1+t)^2
private def eulerFactor (t : ℂ) : ℂ := t * (1+t) / (1-t)
private def euler (h : ℂ → ℂ) (t : ℂ) : ℂ := eulerFactor t * deriv h t
private def quotient (t : ℂ) : ℂ := 1 - parameter t * limitContinuant true t / limitContinuant false t

private theorem analytic_parameter : AnalyticOnNhd ℂ parameter unitDisc := by
  intro t ht
  have hn : ‖t‖ < 1 := by simpa [unitDisc, Metric.mem_ball, dist_zero_right] using ht
  have h : 1 + t ≠ 0 := fun h => scale_ne hn (by simp [scale,h])
  unfold parameter
  fun_prop (disch := positivity)

private theorem analytic_eulerFactor : AnalyticOnNhd ℂ eulerFactor unitDisc := by
  intro t ht
  have hn : ‖t‖ < 1 := by simpa [unitDisc, Metric.mem_ball, dist_zero_right] using ht
  have h : 1 - t ≠ 0 := fun h => scale_ne hn (by simp [scale,h])
  unfold eulerFactor
  fun_prop

private theorem meromorphic_quotient : MeromorphicOn quotient unitDisc := by
  intro t ht
  exact analyticAt_const.meromorphicAt.sub
    (((analytic_parameter t ht).mul (analytic_limit true t ht)).meromorphicAt.div
      (analytic_limit false t ht).meromorphicAt)

private theorem quotient_pole {t : ℂ} (ht : t ∈ unitDisc) (hR : limitContinuant false t = 0) :
    ∃ m : ℤ, m < 0 ∧ meromorphicOrderAt quotient t = m := by
  let R := limitContinuant false
  let N := fun t => R t - parameter t * limitContinuant true t
  have hRn := analytic_limit false t ht
  have hnorm : ‖t‖ < 1 := by simpa [unitDisc, Metric.mem_ball, dist_zero_right] using ht
  have ht₀ : t ≠ 0 := by rintro rfl; simp [limit_at_zero] at hR
  have hp : parameter t ≠ 0 := div_ne_zero ht₀ <| pow_ne_zero _ fun h => scale_ne hnorm (by simp [scale,h])
  have hNn : AnalyticAt ℂ N t := hRn.sub ((analytic_parameter t ht).mul (analytic_limit true t ht))
  have hN : N t ≠ 0 := by simpa [N,R,hR] using mul_ne_zero hp (no_common_zero hnorm hR)
  have hRt : meromorphicOrderAt R t ≠ ⊤ := by
    apply (AnalyticOnNhd.meromorphicOn (analytic_limit false)).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_ball (0:ℂ) 1).isPreconnected (x := 0) (Metric.mem_ball_self (by norm_num)) ht
    rw [(analytic_limit false 0 (Metric.mem_ball_self (by norm_num))).meromorphicOrderAt_eq,
      analyticOrderAt_eq_zero.mpr ?_]
    · simp
    · exact Or.inr (by simp [limit_at_zero])
  have hRo : 0 < meromorphicOrderAt R t :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hRn.meromorphicAt).mp
      (hR ▸ hRn.continuousAt.continuousWithinAt)
  have hloc : quotient =ᶠ[𝓝[≠] t] fun u => N u / R u := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hRn.meromorphicAt).mp hRt] with u hu
    unfold quotient N
    change 1 - parameter u * limitContinuant true u / R u = _
    field_simp [show R u ≠ 0 from hu]
  lift meromorphicOrderAt R t to ℤ using hRt with m hm
  have hm₀ : 0 < m := by exact_mod_cast hRo
  refine ⟨-m, neg_neg_of_pos hm₀, ?_⟩
  rw [meromorphicOrderAt_congr hloc]
  change meromorphicOrderAt (N / R) t = _
  rw [meromorphicOrderAt_div hNn.meromorphicAt hRn.meromorphicAt,
    hNn.meromorphicOrderAt_eq, hNn.analyticOrderAt_eq_zero.mpr hN, ← hm]
  simp

private theorem euler_meromorphic {f : ℂ → ℂ} (h : MeromorphicOn f unitDisc) (k : ℕ) :
    MeromorphicOn (euler^[k] f) unitDisc := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun t ht => (analytic_eulerFactor t ht).meromorphicAt.mul (ih t ht).deriv

private theorem euler_pole {t : ℂ} (ht : t ∈ unitDisc) (ht₀ : t ≠ 0)
    {m : ℤ} (hm : m < 0) (h : meromorphicOrderAt quotient t = m) (k : ℕ) :
    meromorphicOrderAt (euler^[k] quotient) t = ((m - k : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hn : ‖t‖ < 1 := by simpa [unitDisc, Metric.mem_ball, dist_zero_right] using ht
    have he : eulerFactor t ≠ 0 := by
      apply div_ne_zero (mul_ne_zero ht₀ _) <;> intro H <;> exact scale_ne hn (by simp [scale,H])
    have hne : ((m - k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rw [Function.iterate_succ_apply']
    change meromorphicOrderAt (eulerFactor * deriv (euler^[k] quotient)) t = _
    rw [
      meromorphicOrderAt_mul_of_ne_zero (analytic_eulerFactor t ht) he,
      meromorphicOrderAt_deriv_eq_sub_one hne ih]
    congr 1
    omega

private theorem obstruction {C : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} (d : ℕ)
    (hC : ∀ j, AnalyticOnNhd ℂ (C j) unitDisc) (hQ : AnalyticOnNhd ℂ Q unitDisc)
    (hODE : (fun t => ∑ j ∈ Finset.range (d+1), C j t * (euler^[j] quotient) t) =ᶠ[𝓝 0] Q)
    {t : ℂ} (ht : t ∈ unitDisc) (ht₀ : t ≠ 0) (hR : limitContinuant false t = 0) : C d t = 0 := by
  let F : ℕ → ℂ → ℂ := fun j u => C j u * (euler^[j] quotient) u
  let G (n : ℕ) (u : ℂ) := ∑ j ∈ Finset.range n, F j u
  have hF (j : ℕ) : MeromorphicOn (F j) unitDisc := fun u hu =>
    (hC j u hu).meromorphicAt.mul (euler_meromorphic meromorphic_quotient j u hu)
  have hG (n : ℕ) : MeromorphicOn (G n) unitDisc := fun u hu => MeromorphicAt.fun_sum (fun j _ => hF j u hu)
  have heq : meromorphicOrderAt (G (d+1) - Q) t = ⊤ := by
    by_contra ht'
    have h := (hG (d+1) |>.sub hQ.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_ball (0:ℂ) 1).isPreconnected ht (Metric.mem_ball_self (by norm_num)) ht'
    apply h
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hODE.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr hz
  have hQord : meromorphicOrderAt (G (d+1)) t = meromorphicOrderAt Q t := by
    apply meromorphicOrderAt_congr
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp heq] with z hz
    exact sub_eq_zero.mp hz
  by_contra hc
  obtain ⟨m, hm, hp⟩ := quotient_pole ht hR
  have htop : meromorphicOrderAt (F d) t = ((m - d : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (C d * euler^[d] quotient) t = _
    rw [meromorphicOrderAt_mul_of_ne_zero (hC d t ht) hc, euler_pole ht ht₀ hm hp]
  have hterm (j : ℕ) (hj : j < d) : ((m - d : ℤ) : WithTop ℤ) < meromorphicOrderAt (F j) t := by
    change _ < meromorphicOrderAt (C j * euler^[j] quotient) t
    rw [meromorphicOrderAt_mul (hC j t ht).meromorphicAt (euler_meromorphic meromorphic_quotient j t ht),
      euler_pole ht ht₀ hm hp]
    have hb : ((m - d : ℤ) : WithTop ℤ) < ((m - j : ℤ) : WithTop ℤ) := by exact_mod_cast (show m-(d:ℤ) < m-(j:ℤ) by omega)
    exact hb.trans_le (le_add_of_nonneg_left (hC j t ht).meromorphicOrderAt_nonneg)
  have hsum (n : ℕ) (hn : n ≤ d) : ((m - d : ℤ) : WithTop ℤ) < meromorphicOrderAt (G n) t := by
    induction n with
    | zero =>
      have hz : G 0 = 0 := by ext u; simp [G]
      have hzero : meromorphicOrderAt (0 : ℂ → ℂ) t = ⊤ :=
        meromorphicOrderAt_eq_top_iff.mpr EventuallyEq.rfl
      rw [hz,hzero]
      exact WithTop.coe_lt_top _
    | succ n ih =>
      have hGs : G (n+1) = G n + F n := by ext u; simp [G,Finset.sum_range_succ]
      rw [hGs]
      exact (lt_min (ih (by omega)) (hterm n (by omega))).trans_le
        (meromorphicOrderAt_add (hG n t ht) (hF n t ht))
  have hGs : G (d+1) = F d + G d := by ext u; simp [G,Finset.sum_range_succ,add_comm]
  rw [hGs, meromorphicOrderAt_add_eq_left_of_lt (hG d t ht) (htop ▸ hsum d le_rfl), htop] at hQord
  have hnon := (hQ t ht).meromorphicOrderAt_nonneg
  rw [← hQord] at hnon
  exact (not_le_of_gt (show ((m - d : ℤ) : WithTop ℤ) < 0 by exact_mod_cast (show m - (d:ℤ) < 0 by omega))) hnon

open Polynomial

private def weightedSeries (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (n : ℂ)^j * (a n : ℂ) * z^n

private theorem summable_majorant (j : ℕ) : Summable (fun n : ℕ => (n : ℝ)^j * (1/2 : ℝ)^n) :=
  summable_pow_mul_geometric_of_norm_lt_one j (by norm_num)

private theorem weighted_bound {M : ℝ} (hM : 0 < M) (h : ∀ n, (a n : ℝ) ≤ M^n)
    (j n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball 0 (1/(2*M))) :
    ‖(n : ℂ)^j * (a n : ℂ) * z^n‖ ≤ (n : ℝ)^j * (1/2 : ℝ)^n := by
  have hz' : ‖z‖ ≤ 1/(2*M) := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have he : M * ‖z‖ ≤ (1/2 : ℝ) := by
    have H := mul_le_mul_of_nonneg_left hz' hM.le
    have heq : M * (1/(2*M)) = (1/2 : ℝ) := by field_simp
    rwa [heq] at H
  simp only [norm_mul, Complex.norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (n:ℝ)^j * M^n * ‖z‖^n := by gcongr; exact h n
    _ = (n:ℝ)^j * (M * ‖z‖)^n := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by gcongr

private theorem weighted_differentiable {M : ℝ} (hM : 0 < M) (h : ∀ n, (a n : ℝ) ≤ M^n) (j : ℕ) :
    DifferentiableOn ℂ (weightedSeries j) (Metric.ball 0 (1/(2*M))) :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_majorant j)
    (fun n => by fun_prop) Metric.isOpen_ball (fun n _ hz => weighted_bound hM h j n hz)

private theorem weighted_derivative {M : ℝ} (hM : 0 < M) (h : ∀ n, (a n : ℝ) ≤ M^n)
    (j : ℕ) {z : ℂ} (hz : z ∈ Metric.ball 0 (1/(2*M))) :
    z * deriv (weightedSeries j) z = weightedSeries (j+1) z := by
  have hd := Complex.hasSum_deriv_of_summable_norm (F := fun (n : ℕ) (z:ℂ) => (n:ℂ)^j*(a n:ℂ)*z^n)
    (summable_majorant j) (fun n => by fun_prop) Metric.isOpen_ball
    (fun n _ hz => weighted_bound hM h j n hz) hz
  unfold weightedSeries
  rw [← (hd.mul_left z).tsum_eq]
  apply tsum_congr
  intro n
  rw [deriv_const_mul_field, deriv_pow_field]
  cases n with
  | zero => simp [pow_succ]
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [pow_succ (n.succ : ℂ) j, pow_succ z n]
    ring

private theorem deriv_parameter {t : ℂ} (ht : t ∈ unitDisc) :
    deriv parameter t = (1-t)/(1+t)^3 := by
  have hn : ‖t‖ < 1 := by simpa [unitDisc, Metric.mem_ball, dist_zero_right] using ht
  have h : 1 + t ≠ 0 := fun h => scale_ne hn (by simp [scale,h])
  have h₀ : HasDerivAt (fun z : ℂ => 1+z) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have hd := ((hasDerivAt_id t).div (h₀.pow 2) (pow_ne_zero 2 h)).deriv
  change deriv parameter t = _ at hd
  rw [hd]
  simp only [Pi.pow_apply, id_eq]
  field_simp [h]
  ring

private theorem euler_parameter {M : ℝ} (hM : 0 < M) (h : ∀ n, (a n : ℝ) ≤ M^n) (j : ℕ)
    {t : ℂ} (ht : t ∈ unitDisc) (hz : parameter t ∈ Metric.ball 0 (1/(2*M))) :
    euler (weightedSeries j ∘ parameter) t = weightedSeries (j+1) (parameter t) := by
  have hn : ‖t‖ < 1 := by simpa [unitDisc, Metric.mem_ball, dist_zero_right] using ht
  have h₁ : 1 + t ≠ 0 := fun h => scale_ne hn (by simp [scale,h])
  have h₂ : 1 - t ≠ 0 := fun h => scale_ne hn (by simp [scale,h])
  have he : eulerFactor t * deriv parameter t = parameter t := by
    rw [deriv_parameter ht, eulerFactor, parameter]
    field_simp [h₁,h₂]
  rw [euler, deriv_comp t
    ((weighted_differentiable hM h j).differentiableAt (Metric.isOpen_ball.mem_nhds hz))
    ((analytic_parameter t ht).differentiableAt), ← mul_assoc, mul_right_comm, he]
  exact weighted_derivative hM h j hz

private theorem euler_weighted {M : ℝ} (hM : 0 < M) (h : ∀ n, (a n : ℝ) ≤ M^n)
    (hquot : quotient =ᶠ[𝓝 0] weightedSeries 0 ∘ parameter) (j : ℕ) :
    euler^[j] quotient =ᶠ[𝓝 0] weightedSeries j ∘ parameter := by
  induction j with
  | zero => exact hquot
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hball : unitDisc ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
    have hz : ∀ᶠ t in 𝓝 (0 : ℂ), parameter t ∈ Metric.ball 0 (1/(2*M)) := by
      apply (analytic_parameter 0 (mem_of_mem_nhds hball)).continuousAt
      simpa only [parameter, zero_div] using Metric.ball_mem_nhds (0:ℂ) (by positivity : 0 < 1/(2*M))
    filter_upwards [ih.deriv, hball, hz] with t hD ht hz
    have he := euler_parameter hM h j ht hz
    rwa [euler, ← hD] at he

private def shifted (p : ℕ → Polynomial ℚ) (i : ℕ) : Polynomial ℂ :=
  ((p i).map (Rat.castHom ℂ)).comp (X - C (i : ℂ))

private theorem shifted_eval (p : ℕ → Polynomial ℚ) (i n : ℕ) :
    (shifted p i).eval ((n+i : ℕ) : ℂ) = (((p i).eval (n : ℚ) : ℚ) : ℂ) := by
  simp [shifted, Polynomial.eval_comp, Polynomial.eval_map ]

private theorem shifted_ne {p : ℕ → Polynomial ℚ} {i : ℕ} (h : p i ≠ 0) : shifted p i ≠ 0 := by
  intro h0
  have h' := congrArg (fun q : Polynomial ℂ => q.comp (X + C (i : ℂ))) h0
  simp only [shifted, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    add_sub_cancel_right, Polynomial.comp_X, Polynomial.zero_comp] at h'
  exact h ((Polynomial.map_eq_zero_iff (Rat.cast_injective (α := ℂ))).1 h')

private def odeCoeff (r : ℕ) (p : ℕ → Polynomial ℚ) (j : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (r+1), monomial (r-i) ((shifted p i).coeff j)

private theorem odeDegree {r : ℕ} {p : ℕ → Polynomial ℚ} (h : p r ≠ 0) :
    ∃ d : ℕ, odeCoeff r p d ≠ 0 ∧ ∀ i ≤ r, (shifted p i).natDegree ≤ d := by
  classical
  let ds := (Finset.range (r+1)).biUnion fun i => (shifted p i).support
  have hds : ds.Nonempty := by
    obtain ⟨j,hj⟩ := Polynomial.support_nonempty.mpr (shifted_ne h)
    exact ⟨j,Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), hj⟩⟩
  let d := ds.max' hds
  obtain ⟨i,hi,hdi⟩ := Finset.mem_biUnion.mp (Finset.max'_mem ds hds)
  have hi' := Finset.mem_range.mp hi
  have hdi' := Polynomial.mem_support_iff.mp hdi
  refine ⟨d, ?_, ?_⟩
  · intro hn
    have hc : (odeCoeff r p d).coeff (r-i) = (shifted p i).coeff d := by
      simp only [odeCoeff, Polynomial.finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        have hj' := Finset.mem_range.mp hj
        rw [if_neg (by omega)]
      · simp [hi]
    rw [hn, coeff_zero] at hc
    exact hdi' hc.symm
  · intro i hi
    by_cases hz : shifted p i = 0
    · simp [hz]
    · exact Finset.le_max' ds _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
        Polynomial.natDegree_mem_support_of_nonzero hz⟩)

private theorem parameter_inj : InjOn (fun x : ℝ => parameter (x : ℂ)) (Ioo 0 1) := by
  intro x hx y hy he
  have hx₀ : (1 + (x : ℂ)) ≠ 0 := by
    have H : 1 + x ≠ 0 := by have := hx.1; positivity
    exact_mod_cast H
  have hy₀ : (1 + (y : ℂ)) ≠ 0 := by
    have H : 1 + y ≠ 0 := by have := hy.1; positivity
    exact_mod_cast H
  have H := (div_eq_div_iff (pow_ne_zero 2 hx₀) (pow_ne_zero 2 hy₀)).mp he
  have hf : ((x:ℂ) - (y:ℂ)) * (1-(x:ℂ)*(y:ℂ)) = 0 := by linear_combination H
  have hxy : x*y < 1 := by
    calc x*y < x*1 := mul_lt_mul_of_pos_left hy.2 hx.1
         _ < 1 := by simpa using hx.2
  have hn : (1:ℂ) - (x:ℂ)*(y:ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hxy.ne' : 1-x*y ≠ 0)
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn))

private theorem polynomialObstruction {B : ℕ → Polynomial ℂ} {Q : ℂ → ℂ} {d : ℕ}
    (hB : B d ≠ 0) (hQ : AnalyticOnNhd ℂ Q unitDisc)
    (hODE : (fun t => ∑ j ∈ Finset.range (d+1), (B j).eval (parameter t) * (euler^[j] quotient) t)
      =ᶠ[𝓝 0] Q) : False := by
  classical
  let E := {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ limitContinuant false (t : ℂ) = 0}
  have he (t : ℝ) (ht : t ∈ E) : t ∈ Ioo (0:ℝ) 1 := ht.1
  have han (j : ℕ) : AnalyticOnNhd ℂ (fun t => (B j).eval (parameter t)) unitDisc :=
    analytic_parameter.aeval_polynomial (B j)
  have hf : E.Finite := by
    refine Set.Finite.of_finite_image (f := fun t : ℝ => parameter (t : ℂ)) ?_
      (parameter_inj.mono (fun _ hx => he _ hx))
    apply (Polynomial.finite_setOfPred_isRoot hB).subset
    rintro z ⟨t, ht, rfl⟩
    have ht' : (t : ℂ) ∈ unitDisc := by
      simpa [unitDisc, Metric.mem_ball, dist_zero_right, abs_of_pos (he t ht).1] using (he t ht).2
    exact obstruction d han hQ hODE ht' (by exact_mod_cast (he t ht).1.ne') ht.2
  obtain ⟨v,hv,hv0⟩ := denominator_zero_near_one le_rfl (by norm_num : (0:ℝ) < 1)
  obtain ⟨t, ht, hmax⟩ := Set.exists_max_image E id hf ⟨v,hv,hv0⟩
  obtain ⟨u, hu, hu0⟩ := denominator_zero_near_one (he t ht).1.le (he t ht).2
  have hmem : u ∈ E := ⟨⟨(he t ht).1.trans hu.1, hu.2⟩, hu0⟩
  exact (not_lt_of_ge (hmax u hmem)) hu.1

private def odeRemainder (r : ℕ) (p : ℕ → Polynomial ℚ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (r+1), z^(r-i) *
    ∑ n ∈ Finset.range i, (shifted p i).eval (n:ℂ) * (a n : ℂ) * z^n

private theorem odeRemainder_analytic (r : ℕ) (p : ℕ → Polynomial ℚ) :
    AnalyticOnNhd ℂ (odeRemainder r p ∘ parameter) unitDisc := by
  intro t ht
  change AnalyticAt ℂ (fun u => odeRemainder r p (parameter u)) t
  unfold odeRemainder
  apply Finset.analyticAt_fun_sum _
  intro i hi
  apply ((analytic_parameter t ht).pow (r-i)).mul
  apply Finset.analyticAt_fun_sum _
  intro n hn
  exact analyticAt_const.mul ((analytic_parameter t ht).pow n)

private theorem odeIdentity {M : ℝ} (hM : 0 < M) (hGrowth : ∀ n, (a n : ℝ) ≤ M^n)
    {r : ℕ} {p : ℕ → Polynomial ℚ}
    (hRec : ∀ n : ℕ, ∑ i ∈ Finset.range (r+1), (p i).eval (n:ℚ) * (a (n+i) : ℚ) = 0)
    {d : ℕ} (hdeg : ∀ i ≤ r, (shifted p i).natDegree ≤ d)
    {z : ℂ} (hz : z ∈ Metric.ball 0 (1/(2*M))) :
    ∑ j ∈ Finset.range (d+1), (odeCoeff r p j).eval z * weightedSeries j z =
      odeRemainder r p z := by
  let I := Finset.range (r+1)
  let J := Finset.range (d+1)
  let F (i n : ℕ) : ℂ := (shifted p i).eval (n : ℂ) * (a n : ℂ) * z^n
  have hw (j : ℕ) : Summable (fun n : ℕ => (n : ℂ)^j * (a n : ℂ) * z^n) :=
    (summable_majorant j).of_norm_bounded (fun n => weighted_bound hM hGrowth j n hz)
  have hterm (i : ℕ) (hi : i ∈ I) (n : ℕ) : F i n =
      ∑ j ∈ J, (shifted p i).coeff j * ((n:ℂ)^j * (a n:ℂ) * z^n) := by
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [F]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (hdeg i hi')),
      Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsum (i : ℕ) (hi : i ∈ I) : Summable (F i) := by
    exact (summable_sum fun j (_ : j ∈ J) => (hw j).mul_left ((shifted p i).coeff j)).congr
      (fun n => (hterm i hi n).symm)
  have hs (i : ℕ) (hi : i ∈ I) : (∑' n, F i n) =
      ∑ j ∈ J, (shifted p i).coeff j * weightedSeries j z := by
    simp_rw [hterm i hi]
    rw [Summable.tsum_finsetSum (fun j _ => (hw j).mul_left ((shifted p i).coeff j))]
    simp [weightedSeries, tsum_mul_left]
  calc
    _ = ∑ i ∈ I, z^(r-i) * (∑' n, F i n) := by
      simp only [odeCoeff, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hs i hi, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = odeRemainder r p z + ∑' n, ∑ i ∈ I, z^(r-i) * F i (n+i) := by
      rw [Summable.tsum_finsetSum (fun i hi =>
        ((summable_nat_add_iff i).mpr (hsum i hi)).mul_left (z^(r-i)))]
      unfold odeRemainder
      change _ = (∑ i ∈ I, z^(r-i) * ∑ n ∈ Finset.range i, F i n) + _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [tsum_mul_left, ← mul_add, (hsum i hi).sum_add_tsum_nat_add i]
    _ = _ := by
      have hvan (n : ℕ) : ∑ i ∈ I, z^(r-i) * F i (n+i) = 0 := by
        have hcast : ∑ i ∈ I, (((p i).eval (n:ℚ) : ℚ) : ℂ) * (a (n+i) : ℂ) = 0 := by
          exact_mod_cast hRec n
        calc
          _ = (∑ i ∈ I, (((p i).eval (n:ℚ) : ℚ) : ℂ) * (a (n+i) : ℂ)) * z^(n+r) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            have hi' := Finset.mem_range.mp hi
            dsimp [F]
            rw [shifted_eval, show n+r = (r-i)+(n+i) by omega, pow_add]
            ring
          _ = _ := by rw [hcast, zero_mul]
      simp [hvan]

private theorem no_pRecursion_of_quotient {M : ℝ} (hM : 0 < M)
    (hGrowth : ∀ n, (a n : ℝ) ≤ M^n)
    (hquot : quotient =ᶠ[𝓝 0] weightedSeries 0 ∘ parameter) :
    ¬ IsPRecursive (fun n => (a n : ℚ)) := by
  rintro ⟨r,p,hp,hRec⟩
  obtain ⟨d,hd,hdeg⟩ := odeDegree hp
  apply polynomialObstruction hd (odeRemainder_analytic r p)
  have hball : unitDisc ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
  have hz : ∀ᶠ t in 𝓝 (0 : ℂ), parameter t ∈ Metric.ball 0 (1/(2*M)) := by
    apply (analytic_parameter 0 (mem_of_mem_nhds hball)).continuousAt
    simpa only [parameter, zero_div] using Metric.ball_mem_nhds (0:ℂ) (by positivity : 0 < 1/(2*M))
  have hwt := (Finset.eventually_all (Finset.range (d+1))).2
    (fun j _ => euler_weighted hM hGrowth hquot j)
  filter_upwards [hz, hwt] with t ht he
  have H := odeIdentity hM hGrowth hRec hdeg ht
  change _ = odeRemainder r p (parameter t)
  convert H using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j hj]
  rfl

/-- The Taylor series at the origin, regarded as a formal power series. -/
private def taylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

private theorem taylor_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : taylor f = taylor g := by
  ext n
  simp [taylor, h.iteratedDeriv_eq n]

private theorem taylor_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f+g) = taylor f + taylor g := by
  ext n
  simp [taylor, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, mul_add]

private theorem taylor_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f-g) = taylor f - taylor g := by
  ext n
  simp [taylor, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, mul_sub]

private theorem taylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f*g) = taylor f * taylor g := by
  ext n
  simp only [taylor, PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by have := Finset.mem_range.mp hi; omega)]
  field_simp [Nat.factorial_ne_zero]

private theorem taylor_monomial (c : ℂ) (k : ℕ) :
    taylor (fun w => c * w^k) = PowerSeries.C c * PowerSeries.X^k := by
  ext n
  simp only [taylor, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul_X_pow,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases h : n = k
  · subst n
    have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp only [if_true]
    rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · simp [h]

private theorem taylor_coeff {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : HasFPowerSeriesAt f p 0) (n : ℕ) : (PowerSeries.coeff n) (taylor f) = p.coeff n := by
  obtain ⟨r, hr⟩ := hf
  rw [taylor, PowerSeries.coeff_mk, iteratedDeriv_eq_iteratedFDeriv, hr.iteratedFDeriv_eq_sum_of_completeSpace]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [FormalMultilinearSeries.coeff, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rfl

private theorem taylor_dilate {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (q : ℂ) (n : ℕ) :
    (PowerSeries.coeff n) (taylor (fun w => f (q*w))) = q^n * (PowerSeries.coeff n) (taylor f) := by
  obtain ⟨p,hp⟩ := hf
  let u : ℂ →L[ℂ] ℂ := q • ContinuousLinearMap.id ℂ ℂ
  have hu : u 0 = 0 := map_zero _
  have hf' : HasFPowerSeriesAt f p (u 0) := by rwa [hu]
  have h := hf'.compContinuousLinearMap (u := u)
  rw [taylor_coeff (show HasFPowerSeriesAt (fun w => f (q*w)) _ 0 from h), taylor_coeff hp]
  change p n (fun _ => q * 1) = _
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  simp

private def qLeft (t g : ℂ) (w : ℂ) := (t^2*g-t^2*(1+t)) + (t*(1+t)-t^2*g)*w
private def qRight (t : ℂ) (f : ℂ → ℂ) (w : ℂ) :=
  (scale t*w)*f w + (t^2:ℂ)*f (t^2*w) - ((t+t^4)*w)*f (t^2*w) + (t^3*w^2)*f (t^2*w)

private theorem q_coefficients {t g : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hq : qLeft t g =ᶠ[𝓝 0] qRight t f) :
    let c (k : ℕ) := (PowerSeries.coeff k) (taylor f)
    t^2*c 0 = t^2*(g-(1+t)) ∧
      t^4*c 1 + (scale t-(t+t^4))*c 0 = t*(1+t)-t^2*g ∧
      ∀ k, t^(2*k+6)*c (k+2) + (scale t-(1+t^3)*t^(2*k+3))*c (k+1) +
        t^(2*k+3)*c k = 0 := by
  let F (k : ℕ) := (PowerSeries.coeff k) (taylor f)
  let H (w : ℂ) := f (t^2*w)
  have hH : AnalyticAt ℂ H 0 := by
    have h₀ : AnalyticAt ℂ (fun w : ℂ => t^2*w) 0 := by fun_prop
    exact (show AnalyticAt ℂ f (t^2*0) by simpa using hf).comp h₀
  let mon (c : ℂ) (n : ℕ) (w : ℂ) := c * w^n
  have hm (c : ℂ) (n : ℕ) : AnalyticAt ℂ (mon c n) 0 := by unfold mon; fun_prop
  have htleft : qLeft t g = mon (t^2*g-t^2*(1+t)) 0 + mon (t*(1+t)-t^2*g) 1 := by
    ext w
    simp [qLeft, mon]
  have htright : qRight t f = mon (scale t) 1 * f + mon (t^2) 0 * H -
      mon (t+t^4) 1 * H + mon (t^3) 2 * H := by
    ext w
    simp [qRight,mon,H]
  have h := taylor_congr hq
  rw [htleft, htright, taylor_add (hm _ _) (hm _ _),
    taylor_add (((hm _ _).mul hf |>.add ((hm _ _).mul hH)).sub ((hm _ _).mul hH)) ((hm _ _).mul hH),
    taylor_sub ((hm _ _).mul hf |>.add ((hm _ _).mul hH)) ((hm _ _).mul hH),
    taylor_add ((hm _ _).mul hf) ((hm _ _).mul hH)] at h
  simp only [taylor_mul (hm _ _) hf, taylor_mul (hm _ _) hH, mon, taylor_monomial] at h
  have hscale (k : ℕ) : (PowerSeries.coeff k) (taylor H) = (t^2)^k * F k := taylor_dilate hf (t^2) k
  have hc (k : ℕ) := congrArg (PowerSeries.coeff k) h
  have H (k : ℕ) := hc k
  simp only [map_add (PowerSeries.coeff _), map_sub (PowerSeries.coeff _), mul_assoc, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', hscale] at H
  refine ⟨?_, ?_, ?_⟩
  · have H0 := H 0
    norm_num at H0
    dsimp [F] at H0 ⊢
    linear_combination -H0
  · have H1 := H 1
    norm_num at H1
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at H1
    dsimp [F] at H1 ⊢
    linear_combination -H1
  · intro k
    have Hk := H (k+2)
    simp [show k+2 ≠ 1 by omega, show 1 ≤ k+2 by omega,
      show 2 ≤ k+2 by omega, show k+2-1 = k+1 by omega, show k+2-2 = k by omega] at Hk
    dsimp [F] at Hk ⊢
    simp only [← pow_mul, pow_add] at Hk ⊢
    linear_combination -Hk

private theorem scaled_coefficients {t g : ℂ} {c : ℕ → ℂ} (ht : t ≠ 0)
    (h₀ : t^2*c 0 = t^2*(g-(1+t)))
    (h₁ : t^4*c 1 + (scale t-(t+t^4))*c 0 = t*(1+t)-t^2*g)
    (hstep : ∀ k, t^(2*k+6)*c (k+2) + (scale t-(1+t^3)*t^(2*k+3))*c (k+1) +
        t^(2*k+3)*c k = 0) :
    ∀ k, (-1 : ℂ)^k * t^(k*(k+3))*c k = g * numerator false k t + numerator true k t := by
  have h0 : c 0 = g-(1+t) := mul_left_cancel₀ (pow_ne_zero 2 ht) h₀
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [numerator,h0]; ring
  | one =>
    rw [h0] at h₁
    simp only [numerator, Bool.false_eq_true, if_false, if_true, pow_one, Nat.reduceAdd,
      Nat.reduceMul, scale] at h₁ ⊢
    linear_combination -h₁
  | more k hk hk' =>
    have he : (k+2)*(k+2+3) = (k+1)*(k+1+3)+(2*k+6) := by ring
    have he' : (k+1)*(k+1+3)+(2*k+3) = k*(k+3)+(4*k+7) := by ring
    have H := congrArg (fun z : ℂ => (-1:ℂ)^k * t^((k+1)*(k+1+3)) * z) (hstep k)
    have He : (-1:ℂ)^(k+2) = (-1)^k := by rw [pow_add]; norm_num
    have He' : (-1:ℂ)^(k+1) = -((-1)^k) := by rw [pow_succ, mul_neg_one]
    rw [He'] at hk'
    rw [He, he, pow_add]
    simp only [numerator]
    rw [show g * ((scale t - t^(2*k+3)*(1+t^3))*numerator false (k+1) t -
        t^(4*k+7)*numerator false k t) +
        ((scale t - t^(2*k+3)*(1+t^3))*numerator true (k+1) t -
        t^(4*k+7)*numerator true k t) =
        (scale t - t^(2*k+3)*(1+t^3))*(g*numerator false (k+1) t + numerator true (k+1) t) -
        t^(4*k+7)*(g*numerator false k t + numerator true k t) by ring, ← hk', ← hk]
    have he'' : t^((k+1)*(k+1+3))*t^(2*k+3) = t^(k*(k+3))*t^(4*k+7) := by rw [← pow_add, he', pow_add]
    have hrewrite : (-1:ℂ)^k * t^((k+1)*(k+1+3)) *
          (t^(2*k+6)*c (k+2) + (scale t -(1+t^3)*t^(2*k+3))*c (k+1)+ t^(2*k+3)*c k) =
        (-1:ℂ)^k * (t^((k+1)*(k+1+3))*t^(2*k+6))*c (k+2) +
          (scale t - t^(2*k+3)*(1+t^3))*((-1:ℂ)^k*t^((k+1)*(k+1+3))*c (k+1)) +
          (-1:ℂ)^k*(t^((k+1)*(k+1+3))*t^(2*k+3))*c k := by ring
    change _ = _ at H
    rw [hrewrite, he''] at H
    linear_combination H

private theorem q_cancellation {t g : ℂ} (ht : ‖t‖ < 1) (ht₀ : t ≠ 0)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hq : qLeft t g =ᶠ[𝓝 0] qRight t f) :
    g * limitContinuant false t + limitContinuant true t = 0 := by
  let c (k : ℕ) := (PowerSeries.coeff k) (taylor f)
  obtain ⟨h0,h1,hs⟩ := q_coefficients hf hq
  have he (k : ℕ) := scaled_coefficients (c := c) ht₀ h0 h1 hs k
  let X (k : ℕ) := g * continuant false k t + continuant true k t
  have hX (k : ℕ) : X k = (-1 : ℂ)^k * t^(k*(k+3))*c k / scale t ^ k := by
    rw [he k]
    simp [X,continuant,add_div,mul_div_assoc]
  have hlim : Tendsto X atTop (𝓝 (g * limitContinuant false t + limitContinuant true t)) :=
    ((tendsto_continuant false ht).const_mul g).add (tendsto_continuant true ht)
  obtain ⟨p,r,hr⟩ := hf
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0:ℂ) hr.r_pos)
  let y : ℂ := ((ε/2 : ℝ) : ℂ)
  have hyn : ‖y‖ = ε/2 := by simp [y, hε.le]
  have hy : 0 < ‖y‖ := by rw [hyn]; positivity
  have hY : y ∈ Metric.eball (0:ℂ) r := hsub (by
    rw [Metric.mem_ball, dist_zero_right, hyn]
    linarith)
  have H := (hr.hasSum hY).summable.tendsto_atTop_zero
  have hc : Tendsto (fun k => c k * y^k) atTop (𝓝 0) := by
    simpa [FormalMultilinearSeries.apply_eq_prod_smul_coeff, smul_eq_mul, mul_comm, c,
      taylor_coeff hr.hasFPowerSeriesAt] using H
  have hs : 0 < ‖scale t‖ := norm_pos_iff.mpr (scale_ne ht)
  have htend : Tendsto (fun k : ℕ => ‖t‖^(k+3)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) ht).comp (tendsto_add_atTop_nat 3)
  have hnear : ∀ᶠ k : ℕ in atTop, ‖t‖^(k+3) < ‖scale t‖ * ‖y‖ :=
    htend.eventually (gt_mem_nhds (mul_pos hs hy))
  have hbound : ∀ᶠ k in atTop, ‖X k‖ ≤ ‖c k * y^k‖ := by
    filter_upwards [hnear] with k hk
    rw [hX, norm_div, norm_mul, norm_mul, Complex.norm_pow, Complex.norm_pow,
      Complex.norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, Complex.norm_pow]
    rw [show k*(k+3) = (k+3)*k by ring, pow_mul, mul_comm _ (‖c k‖), mul_div_assoc, ← div_pow]
    gcongr
    exact (div_le_iff₀ hs).mpr (by simpa [mul_comm] using hk.le)
  have hXzero : Tendsto X atTop (𝓝 0) := by
    apply squeeze_zero_norm' hbound
    simpa using hc.norm
  exact tendsto_nhds_unique hlim hXzero

private def nonemptySeries (z : ℂ) : ℂ := ∑' n : ℕ, (a (n+1) : ℂ) * z^n

private theorem weighted_zero {M : ℝ} (hM : 0 < M) (hGrowth : ∀ n, (a n : ℝ) ≤ M^n)
    {z : ℂ} (hz : z ∈ Metric.ball 0 (1/(2*M))) :
    weightedSeries 0 z = 1 + z * nonemptySeries z := by
  have hw : Summable (fun n : ℕ => (a n : ℂ) * z^n) := by
    apply (summable_majorant 0).of_norm_bounded
    intro n
    simpa only [pow_zero, one_mul] using weighted_bound hM hGrowth 0 n hz
  have hs := hw.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, term_zero, Nat.cast_one, pow_zero, mul_one, pow_succ] at hs
  simp only [weightedSeries, nonemptySeries, pow_zero, one_mul, ← hs, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  ring

private theorem quotient_of_q {M : ℝ} (hM : 0 < M) (hGrowth : ∀ n, (a n : ℝ) ≤ M^n)
    (hK : ∀ᶠ t : ℂ in 𝓝 0,
      t ≠ 0 → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        qLeft t (nonemptySeries (parameter t)) =ᶠ[𝓝 0] qRight t f) :
    quotient =ᶠ[𝓝 0] weightedSeries 0 ∘ parameter := by
  have hd : unitDisc ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
  have hz : ∀ᶠ t in 𝓝 (0 : ℂ), parameter t ∈ Metric.ball 0 (1/(2*M)) := by
    apply (analytic_parameter 0 (mem_of_mem_nhds hd)).continuousAt
    simpa only [parameter, zero_div] using Metric.ball_mem_nhds (0:ℂ) (by positivity : 0 < 1/(2*M))
  have hr : ∀ᶠ t in 𝓝 (0 : ℂ), limitContinuant false t ≠ 0 :=
    (analytic_limit false 0 (mem_of_mem_nhds hd)).continuousAt
      (isOpen_ne.mem_nhds (by simp [limit_at_zero] : limitContinuant false 0 ≠ 0))
  filter_upwards [hK, hd, hz, hr] with t ht htD htz hR
  rw [Function.comp_apply, weighted_zero hM hGrowth htz]
  by_cases ht0 : t = 0
  · subst t
    simp [quotient,parameter]
  obtain ⟨f,hf,hq⟩ := ht ht0
  have hnorm : ‖t‖ < 1 := by simpa [unitDisc,Metric.mem_ball,dist_zero_right] using htD
  have h := q_cancellation hnorm ht0 hf hq
  unfold quotient
  field_simp [hR]
  linear_combination -(parameter t) * h

private def avoidingPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ avoids (Classical.decPred _) Finset.univ

private theorem avoidingPerms_card (n : ℕ) : (avoidingPerms n).card = a n := by
  have heq : avoidingPerms n = Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      occ σ ![4,1,2,3] = 0 ∧ occ σ ![4,2,3,1] = 0 ∧ occ σ ![4,3,1,2] = 0) := by
    ext σ
    simp [avoidingPerms, avoids_iff]
  rw [heq,a]

private def refinedCoeff (n : ℕ) (x y : ℂ) : ℂ :=
  ∑ σ ∈ avoidingPerms (n+1), x^(state σ).1 * y^(state σ).2

private def refinedSeries (z x y : ℂ) : ℂ := ∑' n, refinedCoeff n x y * z^n

private theorem state_of_blocks {n : ℕ} {σ : Equiv.Perm (Fin (n+1))} {s : ℕ} {m : Fin (n+1)}
    (hb : blocks σ s m) (hmin : ∀ b < s, ¬ suffixOK σ b) : state σ = (n-m.val,m.val-s) := by
  have hle := (suffixOK_iff σ s).mp (suffixOK_of_blocks hb)
  have he : suffixStart σ = s := by
    apply le_antisymm hle
    by_contra! h
    exact hmin _ h ((suffixOK_iff σ _).mpr le_rfl)
  have hb' : blocks σ s (suffixPeak σ) := he ▸ (suffix_peak_exists σ).choose_spec
  have hm : suffixPeak σ = m := σ.injective (le_antisymm
    (blocks_peak hb _ hb'.1) (blocks_peak hb' _ hb.1))
  simp [state,he,hm]

private theorem succAbove_atOrAfter {n : ℕ} {p : Fin (n+1)} {i : Fin n} (h : p.val ≤ i.val) :
    (p.succAbove i).val = i.val+1 := by
  rw [Fin.succAbove_of_le_castSucc _ _ h]
  rfl

private theorem succAbove_before {n : ℕ} {p : Fin (n+1)} {i : Fin n} (h : i.val < p.val) :
    (p.succAbove i).val = i.val := by
  rw [Fin.succAbove_of_castSucc_lt _ _ h]
  rfl

private theorem state_insert_before_peak {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+2))
    (hs : suffixStart σ ≤ p.val) (hp : p.val < (suffixPeak σ).val) :
    state (insertMax p σ) = ((state σ).1,(suffixPeak σ).val-p.val) := by
  let m := suffixPeak σ
  have hB : blocks σ (suffixStart σ) m := (suffix_peak_exists σ).choose_spec
  have hm : p.val ≤ m.val := hp.le
  have hmp := succAbove_atOrAfter (p := p) hm
  have hold (i : Fin (n+2)) (hi : p.val+1 ≤ i.val) :
      ∃ j : Fin (n+1), p.val ≤ j.val ∧ p.succAbove j = i := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ p by intro he; simp [he] at hi)
    refine ⟨j, ?_, rfl⟩
    by_contra! h
    rw [succAbove_before h] at hi
    omega
  have hchildOK : suffixOK (insertMax p σ) (p.val+1) := by
    intro i j k hi hij hjk
    obtain ⟨i,hip,rfl⟩ := hold i hi
    have hj : p.val+1 ≤ j.val := by omega
    obtain ⟨j,hjp,rfl⟩ := hold j hj
    have hk : p.val+1 ≤ k.val := by omega
    obtain ⟨k,hkp,rfl⟩ := hold k hk
    simp only [Fin.succAbove_lt_succAbove_iff] at hij hjk
    simp only [insertMax_old,forbiddenTriple,Fin.castSucc_lt_castSucc_iff]
    exact ((suffixOK_iff σ _).mpr hs) i j k hip hij hjk
  have hchildPeak (i : Fin (n+2)) (hi : p.val+1 ≤ i.val) :
      insertMax p σ i ≤ insertMax p σ (p.succAbove m) := by
    obtain ⟨i,hip,rfl⟩ := hold i hi
    simpa only [insertMax_old,Fin.castSucc_le_castSucc_iff] using blocks_peak hB i (hs.trans hip)
  have hcb : blocks (insertMax p σ) (p.val+1) (p.succAbove m) :=
    blocks_of_suffixOK_of_peak (by rw [hmp]; omega) hchildOK hchildPeak
  have hmin (b : ℕ) (hb : b < p.val+1) : ¬ suffixOK (insertMax p σ) b := by
    intro H
    let i : Fin (n+1) := ⟨p.val, hp.trans m.isLt⟩
    have hpi : p < p.succAbove i := (Fin.lt_succAbove_iff_le_castSucc ..).mpr le_rfl
    have him : i < m := hp
    have hless := hB.2.2.2 i m hs him le_rfl
    apply H p (p.succAbove i) (p.succAbove m) (by omega) hpi (Fin.strictMono_succAbove _ him)
    simp only [forbiddenTriple, insertMax_at, insertMax_old, Fin.castSucc_lt_castSucc_iff]
    exact Or.inr (Or.inr ⟨hless, Fin.castSucc_lt_last _⟩)
  rw [state_of_blocks hcb hmin, hmp]
  change (n+1-(m.val+1),m.val+1-(p.val+1)) = (n-m.val,m.val-p.val)
  congr 1 <;> omega

private theorem suffixOK_delete {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (b : ℕ)
    (h : suffixOK (insertMax p σ) b) : suffixOK σ b := by
  intro i j k hi hij hjk
  have hpos : b ≤ (p.succAbove i).val := by
    by_cases H : p.val ≤ i.val
    · rw [succAbove_atOrAfter H]; omega
    · rw [succAbove_before (by omega : i.val < p.val)]; exact hi
  have H := h _ _ _ hpos (Fin.strictMono_succAbove _ hij) (Fin.strictMono_succAbove _ hjk)
  simpa only [forbiddenTriple,insertMax_old,Fin.castSucc_lt_castSucc_iff] using H

private theorem state_insert_at_peak {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+2))
    (hp : p.val = (suffixPeak σ).val) :
    state (insertMax p σ) = ((state σ).1+1,(state σ).2) := by
  let s := suffixStart σ
  let m := suffixPeak σ
  have hB : blocks σ s m := (suffix_peak_exists σ).choose_spec
  have hp' : p.val = m.val := hp
  have hpre (i : Fin (n+1)) (hi : p.succAbove i < p) : i.val < p.val ∧ (p.succAbove i).val = i.val := by
    have H := (Fin.succAbove_lt_iff_castSucc_lt ..).mp hi
    exact ⟨H, succAbove_before H⟩
  have hpost (i : Fin (n+1)) (hi : p < p.succAbove i) : p.val ≤ i.val :=
    (Fin.lt_succAbove_iff_le_castSucc ..).mp hi
  have hchild : blocks (insertMax p σ) s p := by
    refine ⟨hp'.symm ▸ hB.1, ?_, ?_, ?_⟩
    · intro i j hi hij hjp
      have hip := hij.trans hjp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp.ne
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simp only [insertMax_old, Fin.castSucc_lt_castSucc_iff]
      exact hB.2.1 i j ((hpre i hip).2 ▸ hi) hij (by have := (hpre j hjp).1; omega)
    · intro i j hi hij
      have hj := hi.trans_lt hij
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj.ne'
      rcases eq_or_lt_of_le hi with rfl | hi
      · simp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hi.ne'
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simpa only [insertMax_old, Fin.castSucc_lt_castSucc_iff] using hB.2.2.1 i j (by have := hpost i hi; omega) hij
    · intro i j hi hip hj
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      rcases eq_or_lt_of_le hj with rfl | hj
      · simp
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj.ne'
      simpa only [insertMax_old, Fin.castSucc_lt_castSucc_iff] using hB.2.2.2 i j
        ((hpre i hip).2 ▸ hi) (by have := (hpre i hip).1; omega) (by have := hpost j hj; omega)
  have hmin (b : ℕ) (hb : b < s) : ¬ suffixOK (insertMax p σ) b := by
    intro H
    exact hb.not_ge ((suffixOK_iff σ b).mp (suffixOK_delete σ p b H))
  rw [state_of_blocks hchild hmin]
  change (n+1-p.val,p.val-s) = (n-m.val+1,m.val-s)
  have := m.isLt
  congr 1 <;> omega

private theorem state_insert_after_peak {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+2))
    (hm : (suffixPeak σ).val < p.val) (hp : p.val < n+1) :
    state (insertMax p σ) = (n+1-p.val,0) := by
  let m := suffixPeak σ
  have hB : blocks σ (suffixStart σ) m := (suffix_peak_exists σ).choose_spec
  have hm' : m.val < p.val := hm
  have hchild : blocks (insertMax p σ) p.val p := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · intro i j hi hij hj
      omega
    · intro i j hi hij
      have hj := hi.trans_lt hij
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj.ne'
      rcases eq_or_lt_of_le hi with rfl | hi
      · simp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hi.ne'
      have hi' : p.val ≤ i.val := (Fin.lt_succAbove_iff_le_castSucc ..).mp hi
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simpa only [insertMax_old, Fin.castSucc_lt_castSucc_iff] using hB.2.2.1 i j (by omega) hij
    · intro i j hi hij hj
      omega
  have hmin (b : ℕ) (hb : b < p.val) : ¬ suffixOK (insertMax p σ) b := by
    intro H
    let i : Fin (n+1) := ⟨p.val-1, by omega⟩
    let j : Fin (n+1) := ⟨p.val,hp⟩
    have hip : i.val < p.val := by dsimp [i]; omega
    have hi := succAbove_before (p := p) hip
    have hpi : p.succAbove i < p := (Fin.succAbove_lt_iff_castSucc_lt ..).mpr hip
    have hpj : p < p.succAbove j := (Fin.lt_succAbove_iff_le_castSucc ..).mpr le_rfl
    have hij : i < j := by change p.val-1 < p.val; omega
    have hmi : m ≤ i := by change m.val ≤ p.val-1; omega
    apply H (p.succAbove i) p (p.succAbove j) (by rw [hi]; change b ≤ p.val-1; omega) hpi hpj
    simp only [forbiddenTriple, insertMax_at, insertMax_old, Fin.castSucc_lt_castSucc_iff]
    exact Or.inr (Or.inl ⟨hB.2.2.1 _ _ hmi hij, Fin.castSucc_lt_last _⟩)
  rw [state_of_blocks hchild hmin, Nat.sub_self]

private theorem state_insert_last {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    state (insertMax (Fin.last (n+1)) σ) = (0,(state σ).1+1) := by
  let p := Fin.last (n+1)
  let m := suffixPeak σ
  have hB : blocks σ (suffixStart σ) m := (suffix_peak_exists σ).choose_spec
  have hlast (i : Fin (n+2)) (h : p ≤ i) : i = p := le_antisymm (Fin.le_last _) h
  have hmax (i : Fin (n+2)) : insertMax p σ i ≤ insertMax p σ p := by
    rw [insertMax_at]
    exact Fin.le_last _
  have hchild : blocks (insertMax p σ) m.val p := by
    refine ⟨by have := m.isLt; change m.val ≤ n+1; omega, ?_, ?_, ?_⟩
    · intro i j hi hij hjp
      have hip := hij.trans hjp
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip.ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp.ne
      have hi' : m ≤ i := by simpa [p] using hi
      rw [Fin.succAbove_lt_succAbove_iff] at hij
      simpa only [insertMax_old,Fin.castSucc_lt_castSucc_iff] using hB.2.2.1 i j hi' hij
    · intro i j hi hj
      have hji : j ≤ i := by rw [hlast i hi]; exact Fin.le_last _
      exact (hj.not_ge hji).elim
    · intro i j hi hip hj
      rw [hlast j hj]
      exact lt_of_le_of_ne (hmax _) (fun h => hip.ne ((insertMax p σ).injective h))
  have hmin (b : ℕ) (hb : b < m.val) : ¬ suffixOK (insertMax p σ) b := by
    intro H
    have hb' : b ≤ p.val := by have := m.isLt; change b ≤ n+1; omega
    have hcb := blocks_of_suffixOK_of_peak hb' H (fun i _ => hmax i)
    have hb₀ := (suffixOK_iff σ b).mp (suffixOK_delete σ p b H)
    let i : Fin (n+1) := ⟨b,hb.trans m.isLt⟩
    have him : i < m := hb
    have asc := hB.2.2.2 i m hb₀ him le_rfl
    have des := hcb.2.1 (p.succAbove i) (p.succAbove m) (by simp [p,i])
      (Fin.strictMono_succAbove _ him) (by simp [p])
    simp only [insertMax_old,Fin.castSucc_lt_castSucc_iff] at des
    exact asc.not_ge des.le
  rw [state_of_blocks hchild hmin]
  change (n+1-(n+1),n+1-m.val) = (0,n-m.val+1)
  have := m.isLt
  congr 1 <;> omega

private def childWeight (k l : ℕ) (x y : ℂ) : ℂ :=
  y^(k+1) + (∑ h ∈ Finset.range k, x^(h+1)) + x^(k+1)*y^l + x^k*(∑ h ∈ Finset.range l, y^(h+1))

private theorem sum_Ico_reverse (a b : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ Finset.Ico a b, f (b-p) = ∑ i ∈ Finset.range (b-a), f (i+1) := by
  refine Finset.sum_bij (fun p _ => b-p-1) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hp
    exact Finset.mem_range.mpr (by omega)
  · intro p hp q hq h
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp hp
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp hq
    omega
  · intro i hi
    have H := Finset.mem_range.mp hi
    exact ⟨b-i-1, Finset.mem_Ico.mpr ⟨by omega,by omega⟩, by omega⟩
  · intro p hp
    have H := (Finset.mem_Ico.mp hp).2
    congr 1
    omega

/-- The four insertion families of a suffix with state `(k,l)`. -/
private theorem insertion_weights {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (x y : ℂ) :
    ∑ p : Fin (n+2), (if suffixStart σ ≤ p.val then
      x^(state (insertMax p σ)).1 * y^(state (insertMax p σ)).2 else 0) =
      childWeight (state σ).1 (state σ).2 x y := by
  let s := suffixStart σ
  let m := (suffixPeak σ).val
  let k := (state σ).1
  let l := (state σ).2
  have hsm : s ≤ m := (suffix_peak_exists σ).choose_spec.1
  have hmn : m ≤ n := Nat.le_of_lt_succ (suffixPeak σ).isLt
  have hk : k = n-m := rfl
  have hl : l = m-s := rfl
  let f (p : ℕ) := if p = n+1 then y^(k+1) else if m < p then x^(n+1-p)
    else if p = m then x^(k+1)*y^l else if s ≤ p then x^k*y^(m-p) else 0
  have hval (p : Fin (n+2)) : (if s ≤ p.val then
      x^(state (insertMax p σ)).1 * y^(state (insertMax p σ)).2 else 0) = f p.val := by
    have hp := p.isLt
    by_cases h : p.val = n+1
    · have hlast : p = Fin.last (n+1) := Fin.ext h
      rw [hlast, state_insert_last]
      simp [f,k,show s ≤ n+1 by omega]
    · rcases lt_trichotomy p.val m with hlt | heq | hgt
      · by_cases hsp : s ≤ p.val
        · rw [if_pos hsp, state_insert_before_peak σ p hsp hlt]
          simp [f,h,show ¬m < p.val by omega,hlt.ne,hsp,k,m]
        · simp [f,h,show ¬m < p.val by omega,hlt.ne,hsp]
      · rw [if_pos (show s ≤ p.val by omega), state_insert_at_peak σ p heq]
        simp [f,heq,k,l,show m ≠ n+1 by omega]
      · rw [if_pos (show s ≤ p.val by omega), state_insert_after_peak σ p hgt (by omega)]
        simp [f,h,hgt]
  calc
    _ = ∑ p : Fin (n+2), f p.val := Finset.sum_congr rfl (fun p _ => hval p)
    _ = _ := ?_
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_succ f (n+1),
    ← Finset.sum_range_add_sum_Ico f (show m+1 ≤ n+1 by omega), Finset.sum_range_succ f m,
    ← Finset.sum_range_add_sum_Ico f hsm]
  have hz : (∑ p ∈ Finset.range s, f p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.mem_range.mp hp
    simp [f,show p ≠ n+1 by omega,show ¬m<p by omega,show p≠m by omega,show ¬s≤p by omega]
  have ha : (∑ p ∈ Finset.Ico s m, f p) = x^k*∑ h ∈ Finset.range l, y^(h+1) := by
    rw [hl,Finset.mul_sum, ← sum_Ico_reverse s m (fun h => x^k*y^h)]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hp
    simp [f,show p≠n+1 by omega,show ¬m<p by omega,hhi.ne,hlo]
  have hb : (∑ p ∈ Finset.Ico (m+1) (n+1), f p) = ∑ h ∈ Finset.range k, x^(h+1) := by
    rw [hk, show n-m = n+1-(m+1) by omega, ← sum_Ico_reverse (m+1) (n+1) (fun h => x^h)]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hp
    simp [f,hhi.ne,show m<p by omega]
  rw [hz,ha,hb]
  dsimp [f,childWeight,k,l]
  simp only [show m ≠ n+1 by omega, lt_irrefl, if_false, if_true, zero_add]
  ring

private theorem refinedCoeff_succ (n : ℕ) (x y : ℂ) :
    refinedCoeff (n+1) x y =
      ∑ σ ∈ avoidingPerms (n+1), childWeight (state σ).1 (state σ).2 x y := by
  classical
  let e : (Fin (n+2) × Equiv.Perm (Fin (n+1))) ≃ Equiv.Perm (Fin (n+2)) :=
    Equiv.ofBijective (fun p => insertMax p.1 p.2) ⟨insertMax_injective, insertMax_surjective⟩
  unfold refinedCoeff avoidingPerms
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Fintype.sum_equiv e (fun p => if avoids (e p) then x^(state (e p)).1*y^(state (e p)).2 else 0)
    _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : avoids σ
  · simp only [h, if_true]
    rw [← insertion_weights σ x y]
    apply Finset.sum_congr rfl
    intro p _
    change (if avoids (insertMax p σ) then _ else _) = _
    simp [e, insertMax_avoids, h, suffixOK_iff]
    rfl
  · simp only [h, if_false]
    have he (p : Fin (n+2)) : ¬ avoids (e (p, σ)) := fun hp => h ((insertMax_avoids p σ).mp hp).1
    simp [he]

private theorem geom_succ_mul (x : ℂ) (k : ℕ) :
    (1-x) * (∑ h ∈ Finset.range k, x^(h+1)) = x - x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ x (k+1)]
    ring

private def clearedLeading (x y : ℂ) : ℂ := (1-x)*(x*(1-y)-y)

private theorem childWeight_cleared (k l : ℕ) (x y : ℂ) :
    (1-x)*(1-y)*childWeight k l x y =
      clearedLeading x y*(x^k*y^l) - (x-y)*x^k +
      (1-x)*(1-y)*y*y^k + x*(1-y) := by
  have hx := geom_succ_mul x k
  have hy := geom_succ_mul y l
  unfold childWeight clearedLeading
  calc
    _ = (1-x)*(1-y)*(y^(k+1)+x^(k+1)*y^l) +
        (1-y)*((1-x)*∑ h ∈ Finset.range k, x^(h+1)) +
        (1-x)*x^k*((1-y)*∑ h ∈ Finset.range l, y^(h+1)) := by ring
    _ = _ := by rw [hx, hy]; simp only [pow_succ]; ring

private theorem refinedCoeff_at_one (n : ℕ) : refinedCoeff n 1 1 = (a (n+1) : ℂ) := by
  simp [refinedCoeff, avoidingPerms_card]

private theorem refinedCoeff_cleared (n : ℕ) (x y : ℂ) :
    (1-x)*(1-y)*refinedCoeff (n+1) x y =
      clearedLeading x y * refinedCoeff n x y - (x-y)*refinedCoeff n x 1 +
      ((1-x)*(1-y)*y)*refinedCoeff n y 1 + x*(1-y)*(a (n+1) : ℂ) := by
  rw [refinedCoeff_succ, Finset.mul_sum]
  simp_rw [childWeight_cleared]
  simp only [refinedCoeff, one_pow, mul_one, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring_nf
  rw [Finset.sum_const, nsmul_eq_mul, avoidingPerms_card]
  ring

private theorem refinedCoeff_zero (x y : ℂ) : refinedCoeff 0 x y = 1 := by
  have hcard : (avoidingPerms 1).card = 1 := by
    rw [avoidingPerms_card]
    decide
  obtain ⟨σ,hσ⟩ := Finset.card_eq_one.mp hcard
  have hs := state_sum σ
  have h₁ : (state σ).1 = 0 := by omega
  have h₂ : (state σ).2 = 0 := by omega
  unfold refinedCoeff
  rw [hσ]
  simp [h₁,h₂]

private def mass (n : ℕ) : ℕ := ∑ σ ∈ avoidingPerms (n+1), 2^((state σ).1 + (state σ).2)

private def childMass (k l : ℕ) : ℕ :=
  2^(k+1) + (∑ h ∈ Finset.range k, 2^(h+1)) + 2^(k+1)*2^l + 2^k*(∑ h ∈ Finset.range l, 2^(h+1))

private theorem mass_cast (n : ℕ) : (mass n : ℂ) = refinedCoeff n 2 2 := by
  simp [mass, refinedCoeff, pow_add]

private theorem mass_succ (n : ℕ) : mass (n+1) =
    ∑ σ ∈ avoidingPerms (n+1), childMass (state σ).1 (state σ).2 := by
  have h := (mass_cast (n+1)).trans (refinedCoeff_succ n 2 2)
  have he : (∑ σ ∈ avoidingPerms (n+1), childWeight (state σ).1 (state σ).2 2 2) =
      ((∑ σ ∈ avoidingPerms (n+1), childMass (state σ).1 (state σ).2 : ℕ) : ℂ) := by
    simp [childWeight, childMass]
  rw [he] at h
  exact_mod_cast h

private theorem geometric_mass (k : ℕ) : (∑ h ∈ Finset.range k, 2^(h+1)) + 2 = 2^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (k+1)]
    omega

private theorem childMass_bound (k l : ℕ) : childMass k l ≤ 8*2^(k+l) := by
  have hk : 2^(k+1) ≤ 2*2^(k+l) := by
    rw [pow_succ]
    calc 2^k*2 ≤ 2^(k+l)*2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := Nat.mul_comm _ _
  have hg (j : ℕ) : (∑ h ∈ Finset.range j, 2^(h+1)) ≤ 2^(j+1) := by
    have H := geometric_mass j
    omega
  have hm : 2^k * 2^(l+1) = 2*2^(k+l) := by rw [← pow_add, ← Nat.add_assoc, pow_succ]; ac_rfl
  have hp : 2^(k+1)*2^l = 2*2^(k+l) := by rw [pow_succ, pow_add]; ac_rfl
  have h₁ := (hg k).trans hk
  have h₂ := (Nat.mul_le_mul_left (2^k) (hg l))
  rw [hm] at h₂
  unfold childMass
  omega

private theorem mass_bound (n : ℕ) : mass n ≤ 8^n := by
  induction n with
  | zero =>
    have h := (mass_cast 0).trans (refinedCoeff_zero 2 2)
    have h' : mass 0 = 1 := by exact_mod_cast h
    simp [h']
  | succ n ih =>
    rw [mass_succ]
    calc
      _ ≤ ∑ σ ∈ avoidingPerms (n+1), 8*2^((state σ).1+(state σ).2) :=
        Finset.sum_le_sum (fun σ _ => childMass_bound _ _)
      _ = 8*mass n := by simp [mass, Finset.mul_sum]
      _ ≤ 8^(n+1) := by simpa [pow_succ, mul_comm 8] using Nat.mul_le_mul_left 8 ih

private theorem a_growth (n : ℕ) : (a n : ℝ) ≤ 8^n := by
  cases n with
  | zero => simp [term_zero]
  | succ n =>
    have h : a (n+1) ≤ mass n := by
      rw [← avoidingPerms_card]
      unfold mass
      calc
        _ = ∑ σ ∈ avoidingPerms (n+1), (1:ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun σ _ => by exact Nat.one_le_pow _ _ (by decide))
    have h' := (h.trans (mass_bound n)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    exact_mod_cast h'

private theorem refinedSeries_one (z : ℂ) : refinedSeries z 1 1 = nonemptySeries z := by
  simp [refinedSeries, refinedCoeff, avoidingPerms_card, nonemptySeries]

private theorem refinedCoeff_bound (n : ℕ) {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    ‖refinedCoeff n x y‖ ≤ (a (n+1) : ℝ) * 2^n := by
  unfold refinedCoeff
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ ∈ avoidingPerms (n+1), (2:ℝ)^n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, Complex.norm_pow, Complex.norm_pow]
      calc
        _ ≤ (2:ℝ)^(state σ).1 * 2^(state σ).2 := by gcongr
        _ ≤ _ := by rw [← pow_add, state_sum]; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    _ = _ := by simp [avoidingPerms_card]

private theorem analytic_refined_one {M : ℝ} (hM : 0 < M) (hGrowth : ∀ n, (a n : ℝ) ≤ M^n)
    {z x : ℂ} (hz : ‖z‖ < 1/(4*M)) (hx : ‖x‖ < 2) :
    AnalyticAt ℂ (fun u => refinedSeries z u 1) x := by
  let B := Metric.ball (0:ℂ) 2
  have hB : x ∈ B := by simpa [B,Metric.mem_ball,dist_zero_right] using hx
  apply (Complex.differentiableOn_tsum_of_summable_norm (U := B)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left M)
    (F := fun n u => refinedCoeff n u 1 * z^n) ?_ Metric.isOpen_ball ?_).analyticOnNhd Metric.isOpen_ball x hB
  · intro n
    unfold refinedCoeff
    fun_prop
  · intro n u hu
    have hu' : ‖u‖ < 2 := by simpa [B,Metric.mem_ball,dist_zero_right] using hu
    have hm : M * 2 * ‖z‖ ≤ 1/2 := by
      have H := mul_le_mul_of_nonneg_left hz.le (show 0 ≤ M*2 by positivity)
      have Heq : M*2*(1/(4*M)) = (1/2:ℝ) := by field_simp; norm_num
      rwa [Heq] at H
    rw [norm_mul, Complex.norm_pow]
    calc
      _ ≤ ((a (n+1) : ℝ)*2^n)*‖z‖^n := mul_le_mul_of_nonneg_right
        (refinedCoeff_bound n hu'.le (by norm_num)) (by positivity)
      _ ≤ M^(n+1)*2^n*‖z‖^n := by gcongr; exact hGrowth (n+1)
      _ = M*(M*2*‖z‖)^n := by rw [pow_succ, mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr

private def kernel (z x y : ℂ) : ℂ := (1-y)*(1-z*x)+z*y

private def kernelRhs (z x y U V g : ℂ) : ℂ :=
  (1-y)*(1-x) - z*(x-y)*U + z*y*(1-y)*(1-x)*V + z*x*(1-y)*g

private def changedVariable (t w : ℂ) : ℂ := (1+t)*(1-w)/(1-t*w)

private theorem kernel_transform {t w : ℂ}
    (h₁ : 1+t ≠ 0) (h₂ : 1-t*w ≠ 0) (h₃ : 1-t^3*w ≠ 0) (U V g : ℂ) :
    kernel (parameter t) (changedVariable t w) (changedVariable t (t^2*w)) = 0 ∧
    (1+t)*(1-t^3*w)*
      kernelRhs (parameter t) (changedVariable t w) (changedVariable t (t^2*w)) U V g =
    (scale t*w)*(t*U/(1-t*w)) + t*(t-w)*(1-t^2*w)*(t*V/(1-t^3*w)) - qLeft t g w := by
  unfold kernel kernelRhs parameter changedVariable qLeft scale
  rw [show t * (t^2*w) = t^3*w by ring]
  constructor <;> field_simp [h₁,h₂,h₃] <;> ring

private theorem q_of_kernel {M : ℝ} (hM : 0 < M) (hGrowth : ∀ n, (a n : ℝ) ≤ M^n)
    (hEq : ∀ z x y : ℂ, ‖z‖ < 1/(4*M) → ‖x‖ < 2 → ‖y‖ < 2 →
      kernel z x y * (1-x) * refinedSeries z x y =
        kernelRhs z x y (refinedSeries z x 1) (refinedSeries z y 1) (nonemptySeries z)) :
    ∀ᶠ t : ℂ in 𝓝 0, t ≠ 0 → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      qLeft t (nonemptySeries (parameter t)) =ᶠ[𝓝 0] qRight t f := by
  have hd : unitDisc ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
  have hz : ∀ᶠ t in 𝓝 (0 : ℂ), ‖parameter t‖ < 1/(4*M) := by
    exact ((analytic_parameter 0 (mem_of_mem_nhds hd)).continuousAt.norm).eventually_lt
      continuousAt_const (by simp [parameter]; positivity)
  have ht1 : ∀ᶠ t : ℂ in 𝓝 0, ‖1+t‖ < 2 := by
    exact (by fun_prop : ContinuousAt (fun t : ℂ => ‖1+t‖) 0).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [hd,hz,ht1] with t ht htZ ht1 ht₀
  let z := parameter t
  let x := changedVariable t
  let f : ℂ → ℂ := fun w => t*refinedSeries z (x w) 1 / (1-t*w)
  have hxn : x 0 = 1+t := by simp [x,changedVariable]
  have hxa : AnalyticAt ℂ x 0 := by unfold x changedVariable; fun_prop (disch := norm_num)
  have hxa' : AnalyticAt ℂ (fun w => x (t^2*w)) 0 := by
    have hxa0 : AnalyticAt ℂ x (t^2*0) := by simpa using hxa
    exact hxa0.comp (by fun_prop)
  refine ⟨f, ?_, ?_⟩
  · have hga := (analytic_refined_one hM hGrowth htZ (show ‖x 0‖ < 2 by rw [hxn]; exact ht1)).comp hxa
    exact (analyticAt_const.mul hga).div (by fun_prop) (by norm_num)
  have hx : ∀ᶠ w in 𝓝 (0:ℂ), ‖x w‖ < 2 :=
    hxa.continuousAt.norm.eventually_lt continuousAt_const (by rwa [hxn])
  have hy : ∀ᶠ w in 𝓝 (0:ℂ), ‖x (t^2*w)‖ < 2 :=
    hxa'.continuousAt.norm.eventually_lt continuousAt_const (by simpa [hxn] using ht1)
  have hn (r : ℂ) : ∀ᶠ w in 𝓝 (0:ℂ), 1-r*w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => 1-r*w) 0 := by fun_prop
    exact hc (isOpen_ne.mem_nhds (by norm_num : (fun w : ℂ => 1-r*w) 0 ≠ 0))
  filter_upwards [hx,hy,hn t,hn (t^3)] with w hw hw' h₂ h₃
  have htN : ‖t‖ < 1 := by simpa [unitDisc,Metric.mem_ball,dist_zero_right] using ht
  have h₁ : 1+t ≠ 0 := fun h => scale_ne htN (by simp [scale,h])
  obtain ⟨hk,hr⟩ := kernel_transform (t := t) (w := w) h₁ h₂ h₃
    (refinedSeries z (x w) 1) (refinedSeries z (x (t^2*w)) 1) (nonemptySeries z)
  have hfE := hEq z (x w) (x (t^2*w)) htZ hw hw'
  change kernel z (x w) (x (t^2*w)) = 0 at hk
  rw [hk, zero_mul, zero_mul] at hfE
  change (1+t)*(1-t^3*w)*kernelRhs z (x w) (x (t^2*w)) _ _ _ = _ at hr
  rw [← hfE, mul_zero] at hr
  have hfe : f (t^2*w) = t*refinedSeries z (x (t^2*w)) 1 / (1-t^3*w) := by
    unfold f
    rw [show t*(t^2*w) = t^3*w by ring]
  change qLeft t (nonemptySeries z) w = qRight t f w
  unfold qRight
  rw [hfe]
  dsimp only [f]
  linear_combination hr

private theorem refined_summable {z x y : ℂ} (hz : ‖z‖ < 1/(4*(8:ℝ)))
    (hx : ‖x‖ < 2) (hy : ‖y‖ < 2) : Summable (fun n => refinedCoeff n x y * z^n) := by
  have hs : Summable (fun n : ℕ => 8 * (1/2 : ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 8
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, Complex.norm_pow]
  have hZ : (8:ℝ)*2*‖z‖ ≤ 1/2 := by linarith
  calc
    _ ≤ ((a (n+1) : ℝ)*2^n)*‖z‖^n :=
      mul_le_mul_of_nonneg_right (refinedCoeff_bound n hx.le hy.le) (by positivity)
    _ ≤ (8:ℝ)^(n+1)*2^n*‖z‖^n := by gcongr; exact a_growth (n+1)
    _ = 8*(8*2*‖z‖)^n := by rw [pow_succ, mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

private theorem sum_kernel {z x y : ℂ} (hz : ‖z‖ < 1/(4*(8:ℝ)))
    (hx : ‖x‖ < 2) (hy : ‖y‖ < 2) :
    kernel z x y * (1-x) * refinedSeries z x y =
      kernelRhs z x y (refinedSeries z x 1) (refinedSeries z y 1) (nonemptySeries z) := by
  have h1 : ‖(1:ℂ)‖ < 2 := by norm_num
  have hXY := (refined_summable hz hx hy).hasSum
  have hX1 := (refined_summable hz hx h1).hasSum
  have hY1 := (refined_summable hz hy h1).hasSum
  have h11 := (refined_summable hz h1 h1).hasSum
  have hshift : HasSum (fun n : ℕ => refinedCoeff (n+1) x y * z^(n+1)) (refinedSeries z x y - 1) := by
    have hs := (refined_summable hz hx hy).sum_add_tsum_nat_add 1
    have ht := ((summable_nat_add_iff 1).2 (refined_summable hz hx hy)).hasSum
    simp only [Finset.sum_range_one, refinedCoeff_zero, pow_zero, mul_one] at hs
    have heq : refinedSeries z x y - 1 = ∑' n, refinedCoeff (n+1) x y * z^(n+1) := by
      change (∑' n, refinedCoeff n x y * z^n) - 1 = ∑' n, refinedCoeff (n+1) x y * z^(n+1)
      rw [← hs]
      ring
    rw [heq]
    exact ht
  have hL := hshift.mul_left ((1-x)*(1-y))
  have hR := ((((hXY.mul_left (z*clearedLeading x y)).sub (hX1.mul_left (z*(x-y)))).add
      (hY1.mul_left (z*((1-x)*(1-y)*y)))).add (h11.mul_left (z*x*(1-y))))
  have he := hL.unique (hR.congr_fun (fun n => by
    simp only [pow_succ z n, refinedCoeff_at_one]
    linear_combination (z^n*z) * refinedCoeff_cleared n x y))
  change (1-x)*(1-y)*(refinedSeries z x y - 1) =
    z*clearedLeading x y*refinedSeries z x y - z*(x-y)*refinedSeries z x 1 +
      z*((1-x)*(1-y)*y)*refinedSeries z y 1 + z*x*(1-y)*refinedSeries z 1 1 at he
  rw [refinedSeries_one] at he
  unfold kernel kernelRhs clearedLeading at *
  linear_combination he

private theorem refined_functional_equation :
    ∃ M : ℝ, 0 < M ∧ (∀ n, (a n : ℝ) ≤ M^n) ∧
      ∀ z x y : ℂ, ‖z‖ < 1/(4*M) → ‖x‖ < 2 → ‖y‖ < 2 →
        kernel z x y * (1-x) * refinedSeries z x y =
          kernelRhs z x y (refinedSeries z x 1) (refinedSeries z y 1) (nonemptySeries z) :=
  ⟨8, by norm_num, a_growth, fun _ _ _ => sum_kernel⟩

private theorem non_p_recursive : ¬ IsPRecursive (fun n => (a n : ℚ)) := by
  obtain ⟨M,hM,hG,hEq⟩ := refined_functional_equation
  exact no_pRecursion_of_quotient hM hG (quotient_of_q hM hG (q_of_kernel hM hG hEq))

end A257562Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a257562.main := A257562Proof.non_p_recursive
