import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2
import Mathlib

namespace OMA.S39X

/-- A 4-AP-free set (in the sense of `Set.IsAPOfLengthFree`) has no step `a, a+d, a+2d, a+3d` with `d > 0`. -/
theorem no_step_of_free4 {A : Set ℕ} (hA : A.IsAPOfLengthFree 4) (a d : ℕ) (hd : 0 < d)
    (h : ∀ i < 4, a + i * d ∈ A) : False := by
  have hsub : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (4 : ℕ∞))} ⊆ A := by
    rintro x ⟨n, hn, rfl⟩
    have hn4 : n < 4 := by exact_mod_cast hn
    simpa [smul_eq_mul] using h n hn4
  have hset : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (4 : ℕ∞))} =
      (((Finset.range 4).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      smul_eq_mul]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n hmn
    have h1 : m * d = n * d := by simpa using hmn
    exact Nat.eq_of_mul_eq_mul_right hd h1
  have hcard : ENat.card {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (4 : ℕ∞))} = 4 := by
    show Set.encard _ = 4
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj]
    simp
  have := hA _ hsub ⟨a, d, hcard, rfl⟩
  exact absurd this (by decide)

/-- Conversely, no step of length 4 gives 4-AP-freeness. -/
theorem free4_of_no_step {A : Set ℕ}
    (h : ∀ a d : ℕ, 0 < d → (∀ i < 4, a + i * d ∈ A) → False) : A.IsAPOfLengthFree 4 := by
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  exfalso
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : t ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, _, rfl⟩
      simp
    have hle : t.encard ≤ 1 := by
      have := Set.encard_le_encard hsub
      simpa using this
    have h4 : t.encard = 4 := hcard
    rw [h4] at hle
    exact absurd hle (by decide)
  · apply h a d hd
    intro i hi
    apply ht
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- No three-term progression `a, a+d, a+2d` with `d > 0` in a finite set. -/
def NoAP3 (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ A → a + d ∈ A → a + 2 * d ∈ A → False

/-- The doubling step: `A ⊆ [1, M]` gives `A ∪ (A + 2M) ⊆ [1, 3M]`. -/
def dbl (M : ℕ) (A : Finset ℕ) : Finset ℕ := A ∪ A.image (fun x => x + 2 * M)

theorem mem_dbl {M : ℕ} {A : Finset ℕ} {x : ℕ} :
    x ∈ dbl M A ↔ x ∈ A ∨ ∃ y ∈ A, y + 2 * M = x := by
  simp [dbl]

theorem dbl_sub {M : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) :
    dbl M A ⊆ Finset.Icc 1 (3 * M) := by
  intro x hx
  rcases mem_dbl.mp hx with h | ⟨y, hy, rfl⟩
  · have := Finset.mem_Icc.mp (hA h)
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  · have := Finset.mem_Icc.mp (hA hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem dbl_card {M : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) :
    (dbl M A).card = 2 * A.card := by
  unfold dbl
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (add_left_injective _)]
    ring
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have h1 := Finset.mem_Icc.mp (hA hx)
    have h2 := Finset.mem_Icc.mp (hA hy)
    omega

theorem dbl_noAP3 {M : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) (h3 : NoAP3 A) :
    NoAP3 (dbl M A) := by
  intro a d hd h0 h1 h2
  have bnd : ∀ x, x ∈ dbl M A → (x ∈ A ∧ 1 ≤ x ∧ x ≤ M) ∨
      (∃ y ∈ A, y + 2 * M = x ∧ 1 ≤ y ∧ y ≤ M) := by
    intro x hx
    rcases mem_dbl.mp hx with h | ⟨y, hy, hyx⟩
    · have := Finset.mem_Icc.mp (hA h)
      exact Or.inl ⟨h, this.1, this.2⟩
    · have := Finset.mem_Icc.mp (hA hy)
      exact Or.inr ⟨y, hy, hyx, this.1, this.2⟩
  rcases bnd _ h0 with ⟨a0, a1, a2⟩ | ⟨y0, hy0, e0, b0, c0⟩ <;>
  rcases bnd _ h1 with ⟨d0, d1, d2⟩ | ⟨y1, hy1, e1, b1, c1⟩ <;>
  rcases bnd _ h2 with ⟨f0, f1, f2⟩ | ⟨y2, hy2, e2, b2, c2⟩
  · exact h3 a d hd a0 d0 f0
  all_goals first
    | omega
    | (have hy1' : y1 = y0 + d := by omega
       have hy2' : y2 = y0 + 2 * d := by omega
       subst hy1' hy2'
       exact h3 y0 d hd hy0 hy1 hy2)

/-- The iterated doubling of `{1}`: a 3-AP-free subset of `[1, 3^m]` with `2^m` elements. -/
def seq : ℕ → Finset ℕ
  | 0 => {1}
  | m + 1 => dbl (3 ^ m) (seq m)

theorem seq_prop (m : ℕ) : seq m ⊆ Finset.Icc 1 (3 ^ m) ∧ (seq m).card = 2 ^ m ∧ NoAP3 (seq m) := by
  induction m with
  | zero =>
    refine ⟨by simp [seq], by simp [seq], ?_⟩
    intro a d hd h0 h1 _
    simp [seq] at h0 h1
    omega
  | succ m ih =>
    obtain ⟨hs, hc, hn⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have := dbl_sub hs
      simpa [seq, pow_succ, mul_comm] using this
    · simp only [seq]
      rw [dbl_card hs, hc, pow_succ]
      ring
    · exact dbl_noAP3 hs hn

/-- `r 4 L` is attained and bounds every 4-AP-free subset of `[1, L]`. -/
theorem r4_facts (L : ℕ) :
    (∃ Y : Finset ℕ, Y ⊆ Finset.Icc 1 L ∧ (Y : Set ℕ).IsAPOfLengthFree 4 ∧ Y.card = Erdos142.r 4 L) ∧
    (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L → (S : Set ℕ).IsAPOfLengthFree 4 → S.card ≤ Erdos142.r 4 L) := by
  set T : Set ℕ := {n | ∃ (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree 4), S.card = n}
    with hT
  have hrT : Erdos142.r 4 L = sSup T := rfl
  have hne : T.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hap
    have : t = ∅ := by simpa using ht
    subst this
    exfalso
    exact Set.not_isAPOfLength_empty (α := ℕ) (l := 4) (by decide) hap
  have hbdd : BddAbove T := by
    refine ⟨L, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    have := Finset.card_le_card hS
    simpa using this
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, hf, hc⟩ := Nat.sSup_mem hne hbdd
    exact ⟨S, hS, hf, by rw [hc, hrT]⟩
  · intro S hS hf
    rw [hrT]
    exact le_csSup hbdd ⟨S, hS, hf, rfl⟩

theorem pow_bound (m : ℕ) (hm : 9 ≤ m) : 13 * 3 ^ m ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ, pow_succ]
    generalize 3 ^ m = x at *
    generalize 4 ^ m = y at *
    omega

/-- `r 4 L` is larger than `2 √L` once `L ≥ 3^9`. -/
theorem r4_large (L : ℕ) (hL : 3 ^ 9 ≤ L) : 4 * L < (Erdos142.r 4 L) ^ 2 := by
  set m := Nat.log 3 L with hm
  have hL0 : L ≠ 0 := by positivity
  have h1 : 3 ^ m ≤ L := Nat.pow_log_le_self 3 hL0
  have h2 : L < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have h9 : 9 ≤ m := by
    rw [hm]
    exact (Nat.le_log_iff_pow_le (by norm_num) hL0).mpr hL
  obtain ⟨hs, hc, hn⟩ := seq_prop m
  have hsub : seq m ⊆ Finset.Icc 1 L :=
    hs.trans (Finset.Icc_subset_Icc le_rfl h1)
  have hfree : ((seq m : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
    apply free4_of_no_step
    intro a d hd h
    exact hn a d hd (by simpa using h 0 (by norm_num)) (by simpa using h 1 (by norm_num))
      (by simpa using h 2 (by norm_num))
  have hr : 2 ^ m ≤ Erdos142.r 4 L := hc ▸ (r4_facts L).2 _ hsub hfree
  have hp := pow_bound m h9
  have hsq : 4 ^ m ≤ (Erdos142.r 4 L) ^ 2 := by
    have : (2 ^ m) ^ 2 ≤ (Erdos142.r 4 L) ^ 2 := Nat.pow_le_pow_left hr 2
    calc 4 ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ _ := this
  have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  omega

theorem h3_main : ∀ᶠ L : ℕ in Filter.atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L →
    (X : Set ℕ).IsAPOfLengthFree 4 → ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4 * L) ∧
      (Z : Set ℕ).IsAPOfLengthFree 4 ∧ Erdos142.r 4 L + X.card ≤ Z.card ∧ 4 * L < Z.card ^ 2 := by
  filter_upwards [Filter.eventually_ge_atTop (3 ^ 9)] with L hL
  intro X hX hXf
  obtain ⟨Y, hY, hYf, hYc⟩ := (r4_facts L).1
  set Z : Finset ℕ := X ∪ Y.image (fun y => y + 2 * L) with hZ
  have hdisj : Disjoint X (Y.image (fun y => y + 2 * L)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have h1 := Finset.mem_Icc.mp (hX hx)
    have h2 := Finset.mem_Icc.mp (hY hy)
    omega
  have hcard : Z.card = X.card + Erdos142.r 4 L := by
    rw [hZ, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective _), hYc]
  have bnd : ∀ x, x ∈ Z → (x ∈ X ∧ 1 ≤ x ∧ x ≤ L) ∨
      (∃ y ∈ Y, y + 2 * L = x ∧ 1 ≤ y ∧ y ≤ L) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp (hX h)
      exact Or.inl ⟨h, this.1, this.2⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
      have := Finset.mem_Icc.mp (hY hy)
      exact Or.inr ⟨y, hy, hyx, this.1, this.2⟩
  refine ⟨Z, Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases bnd x hx with ⟨_, h1, h2⟩ | ⟨y, _, rfl, h1, h2⟩
    · exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · apply free4_of_no_step
    intro a d hd h
    have m0 : a ∈ (Z : Set ℕ) := by simpa using h 0 (by norm_num)
    have m1 : a + d ∈ (Z : Set ℕ) := by simpa using h 1 (by norm_num)
    have m2 : a + 2 * d ∈ (Z : Set ℕ) := by simpa using h 2 (by norm_num)
    have m3 : a + 3 * d ∈ (Z : Set ℕ) := by simpa using h 3 (by norm_num)
    rw [Finset.mem_coe] at m0 m1 m2 m3
    rcases bnd _ m0 with ⟨a0, a1, a2⟩ | ⟨y0, hy0, e0, b0, c0⟩ <;>
    rcases bnd _ m1 with ⟨d0, d1, d2⟩ | ⟨y1, hy1, e1, b1, c1⟩ <;>
    rcases bnd _ m2 with ⟨f0, f1, f2⟩ | ⟨y2, hy2, e2, b2, c2⟩ <;>
    rcases bnd _ m3 with ⟨g0, g1, g2⟩ | ⟨y3, hy3, e3, b3, c3⟩
    · apply no_step_of_free4 hXf a d hd
      intro i hi
      interval_cases i
      · simpa using a0
      · simpa using d0
      · simpa using f0
      · simpa using g0
    all_goals first
      | omega
      | (apply no_step_of_free4 hYf y0 d hd
         intro i hi
         have hy1' : y1 = y0 + d := by omega
         have hy2' : y2 = y0 + 2 * d := by omega
         have hy3' : y3 = y0 + 3 * d := by omega
         subst hy1' hy2' hy3'
         interval_cases i
         · simpa using hy0
         · simpa using hy1
         · simpa using hy2
         · simpa using hy3)
  · omega
  · have := r4_large L hL
    have hle : Erdos142.r 4 L ≤ Z.card := by omega
    have : (Erdos142.r 4 L) ^ 2 ≤ Z.card ^ 2 := Nat.pow_le_pow_left hle 2
    omega

end OMA.S39X

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2.H3 :=
  OMA.S39X.h3_main
