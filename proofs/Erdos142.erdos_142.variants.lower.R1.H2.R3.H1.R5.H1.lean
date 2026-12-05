import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5
import Mathlib

theorem OMA.free_of_no_step {A : Set ℕ} {k : ℕ}
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) : A.IsAPOfLengthFree k := by
  intro t ht hap
  by_contra hk
  have hk1 : 1 < k := by
    have : (1 : ℕ∞) < (k : ℕ∞) := lt_of_not_ge hk
    exact_mod_cast this
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply h
  have hmem : ∀ i < k, a + i * d ∈ t := by
    intro i hi
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  refine ⟨a, d, ?_, fun i hi => ht (hmem i hi)⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    have hsub : t ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, _, rfl⟩
      simp
    have hfin : t.Finite := (Set.finite_singleton a).subset hsub
    have hle : t.ncard ≤ 1 := by
      have := Set.ncard_le_ncard hsub (Set.finite_singleton a)
      simpa using this
    have hc : ENat.card t = (t.ncard : ℕ∞) := by
      have := hfin.fintype
      rw [Set.ncard_eq_toFinset_card', ENat.card_eq_coe_fintype_card, Set.toFinset_card]
    rw [hc] at hcard
    have : t.ncard = k := by exact_mod_cast hcard
    omega
  · exact hd

namespace OMA.PC

theorem no_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  classical
  rintro ⟨a, d, hd, hmem⟩
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hsub : (((Finset.range k).image fun i => a + i * d : Finset ℕ) : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (((Finset.range k).image fun i => a + i * d : Finset ℕ) : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [Finset.card_image_of_injective _ hinj], ?_⟩
    ext x
    simp
  have hle := hfree _ hsub hap
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- sequences with vanishing second differences in a set without positive-step progressions -/
theorem const_of_noStep {A : Set ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) (s : ℕ → ℕ)
    (hs : ∀ i, i < k → s i ∈ A) (h2 : ∀ i, i + 2 < k → s i + s (i + 2) = 2 * s (i + 1)) :
    ∀ i, i < k → s i = s 0 := by
  have hlin : ∀ i, i < k → (s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | _ | i
      · simp
      · simp
      · have a1 := ih i (by omega) (by omega)
        have a2 := ih (i + 1) (by omega) (by omega)
        have a3 := h2 i (by omega)
        have a3' : (s i : ℤ) + s (i + 2) = 2 * s (i + 1) := by exact_mod_cast a3
        push_cast at a2 ⊢
        linarith
  rcases lt_trichotomy (s 1) (s 0) with hlt | heq | hgt
  · exfalso
    apply hno
    refine ⟨s (k - 1), s 0 - s 1, by omega, fun i hi => ?_⟩
    have h1 := hlin (k - 1) (by omega)
    have h3 := hlin (k - 1 - i) (by omega)
    have e : s (k - 1) + i * (s 0 - s 1) = s (k - 1 - i) := by
      zify [hlt.le]
      rw [Nat.cast_sub (by omega : i ≤ k - 1)] at h3
      linarith
    rw [e]
    exact hs _ (by omega)
  · intro i hi
    have := hlin i hi
    rw [heq] at this
    have : (s i : ℤ) = s 0 := by simpa using this
    exact_mod_cast this
  · exfalso
    apply hno
    refine ⟨s 0, s 1 - s 0, by omega, fun i hi => ?_⟩
    have h1 := hlin i hi
    have e : s 0 + i * (s 1 - s 0) = s i := by
      zify [hgt.le]
      linarith
    rw [e]
    exact hs i hi

theorem divmod_unique {B a b X Y : ℕ} (ha : a < B) (hb : b < B) (h : a + B * X = b + B * Y) :
    a = b ∧ X = Y := by
  have h1 : (a + B * X) % B = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (b + B * Y) % B = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hab : a = b := by rw [← h1, ← h2, h]
  subst hab
  have hB : 0 < B := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)⟩

/-- the shifted digit box -/
def box (A : Finset ℕ) (B : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 => (A ×ˢ box A B j).image (fun q => (q.1 - 1) + B * q.2)

theorem box_lt (A : Finset ℕ) (n : ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n) :
    ∀ j, ∀ x ∈ box A (2 * n) j, x < (2 * n) ^ j := by
  intro j
  induction j with
  | zero => intro x hx; simp [box] at hx; simp [hx]
  | succ j ih =>
    intro x hx
    simp only [box, Finset.mem_image, Finset.mem_product] at hx
    obtain ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩ := hx
    have h1 := hA a ha
    have h2 := ih y hy
    have h3 : 2 * n * (y + 1) ≤ 2 * n * (2 * n) ^ j := Nat.mul_le_mul_left _ h2
    simp only
    rw [pow_succ, mul_comm ((2 * n) ^ j)]
    have ha1 : a - 1 < 2 * n := by omega
    have h5 : a - 1 + 2 * n * y < 2 * n + 2 * n * y := Nat.add_lt_add_right ha1 _
    have h4 : 2 * n * (y + 1) = 2 * n + 2 * n * y := by ring
    linarith

theorem box_card (A : Finset ℕ) (n : ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n) :
    ∀ j, (box A (2 * n) j).card = A.card ^ j := by
  intro j
  induction j with
  | zero => simp [box]
  | succ j ih =>
    simp only [box]
    rw [Finset.card_image_of_injOn, Finset.card_product, ih, pow_succ, mul_comm]
    rintro ⟨a, y⟩ hq ⟨a', y'⟩ hq' h
    have ha := hA a (Finset.mem_product.mp hq).1
    have ha' := hA a' (Finset.mem_product.mp hq').1
    obtain ⟨e1, e2⟩ := divmod_unique (B := 2 * n) (by omega) (by omega) h
    have : a = a' := by omega
    exact Prod.ext this e2

theorem box_const (A : Finset ℕ) (n k : ℕ) (hk : 2 ≤ k) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ (A : Set ℕ)) :
    ∀ j, ∀ s : ℕ → ℕ, (∀ i, i < k → s i ∈ box A (2 * n) j) →
      (∀ i, i + 2 < k → s i + s (i + 2) = 2 * s (i + 1)) → ∀ i, i < k → s i = s 0 := by
  intro j
  induction j with
  | zero =>
    intro s hs _ i hi
    have h1 := hs i hi
    have h0 := hs 0 (by omega)
    simp [box] at h1 h0
    rw [h1, h0]
  | succ j ih =>
    intro s hs h2 i hi
    have hsel : ∀ i, i < k → ∃ a y, a ∈ A ∧ y ∈ box A (2 * n) j ∧ s i = (a - 1) + 2 * n * y := by
      intro i hi
      have := hs i hi
      simp only [box, Finset.mem_image, Finset.mem_product] at this
      obtain ⟨⟨a, y⟩, ⟨ha, hy⟩, he⟩ := this
      exact ⟨a, y, ha, hy, he.symm⟩
    choose! al yy hal hyy hse using hsel
    have hsplit : ∀ i, i + 2 < k → al i + al (i + 2) = 2 * al (i + 1) ∧
        yy i + yy (i + 2) = 2 * yy (i + 1) := by
      intro i hi2
      have e := h2 i hi2
      rw [hse i (by omega), hse (i + 1) (by omega), hse (i + 2) hi2] at e
      have b0 := hA _ (hal i (by omega))
      have b1 := hA _ (hal (i + 1) (by omega))
      have b2 := hA _ (hal (i + 2) hi2)
      have e' : ((al i - 1) + (al (i + 2) - 1)) + 2 * n * (yy i + yy (i + 2)) =
          (2 * (al (i + 1) - 1)) + 2 * n * (2 * yy (i + 1)) := by
        linarith
      obtain ⟨u1, u2⟩ := divmod_unique (B := 2 * n) (by omega) (by omega) e'
      exact ⟨by omega, u2⟩
    have hac := const_of_noStep hk hno al (fun i hi => Finset.mem_coe.mpr (hal i hi))
      (fun i hi => (hsplit i hi).1) i hi
    have hyc := ih yy hyy (fun i hi => (hsplit i hi).2) i hi
    rw [hse i hi, hse 0 (by omega), hac, hyc]

end OMA.PC

open OMA.PC in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5.H1 := by
  intro k n hk hn
  classical
  -- an extremal set in [1, n]
  have hbdd : BddAbove {c | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 n,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = c} := by
    refine ⟨n, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 n)
  have hne : {c | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 n,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = c}.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hap
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hap)).elim
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := Nat.sSup_mem hne hbdd
  have hAcard' : A.card = Erdos142.r k n := hAcard
  have hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n := fun x hx => Finset.mem_Icc.mp (hAsub hx)
  have hno := no_step (k := k) (by omega) hAfree
  set T := (box A (2 * n) k).image (fun x => x + 1) with hT
  have hTcard : T.card = (Erdos142.r k n) ^ k := by
    rw [hT, Finset.card_image_of_injective _ (add_left_injective 1), box_card A n hA, hAcard']
  have hTsub : T ⊆ Finset.Icc 1 ((2 * n) ^ k) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := box_lt A n hA k y hy
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hTfree : ((T : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply OMA.free_of_no_step
    rintro ⟨a, d, hd, hmem⟩
    have hsel : ∀ i, i < k → a + i * d - 1 ∈ box A (2 * n) k ∧ 1 ≤ a + i * d := by
      intro i hi
      have := hmem i hi
      rw [hT] at this
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp this)
      have : a + i * d - 1 = y := by omega
      exact ⟨this ▸ hy, by omega⟩
    have hc := box_const A n k (by omega) hA hno k (fun i => a + i * d - 1)
      (fun i hi => (hsel i hi).1)
      (fun i hi => by
        have h0 := (hsel i (by omega)).2
        have h1 := (hsel (i + 1) (by omega)).2
        have h2 := (hsel (i + 2) hi).2
        have e1 : (i + 1) * d = i * d + d := by ring
        have e2 : (i + 2) * d = i * d + 2 * d := by ring
        show a + i * d - 1 + (a + (i + 2) * d - 1) = 2 * (a + (i + 1) * d - 1)
        omega) 1 (by omega)
    have h0 := (hsel 0 (by omega)).2
    have hc' : a + 1 * d - 1 = a + 0 * d - 1 := hc
    omega
  simp only [bind, pure]
  rw [← hTcard, ← Finset.card_powersetCard ((2 * n) ^ (k - 1)) T]
  apply Finset.card_le_card_of_injOn (fun S : Finset ℕ => (S : Set ℕ))
  · intro S hS
    have hS' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sup]
    refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨hS'.1.trans hTsub, hS'.2⟩,
      Finset.mem_singleton_self _⟩, ?_⟩
    intro t ht hap
    exact hTfree t (ht.trans (by exact_mod_cast hS'.1)) hap
  · exact Finset.coe_injective.injOn
