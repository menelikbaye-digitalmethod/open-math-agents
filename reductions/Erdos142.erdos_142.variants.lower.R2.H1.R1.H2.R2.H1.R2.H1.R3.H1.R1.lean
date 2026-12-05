import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R3.H1.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R3.H1
-- Credit: @pmcao
-- uses note #236691

/-!
# Popular Discrete Derivative Slice, Sub-Behrend Elimination, and Linear 3-AP Regimes

We reduce the high-quadruple-energy small-sumset lattice-model extraction step
`OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H1` via:

1. `unit_sphere_model`: embeds any nonempty `B ⊆ [1, N]` injectively onto standard basis vectors
   in `ℤ^N` with squared-norm palette size `1`.
2. `reflected_translate_unit_model`: unconditionally resolves the sub-Behrend density regime
   `N * |A| ≤ (r 3 N)^2` with `K = 4` by averaging reflected translates of an extremal 3-AP-free
   subset of `[1, N]`.
3. `linear_ap3_unit_model`: unconditionally resolves bounded global 3-AP count `T(A) ≤ 10 * N`
   with `K = 11` by applying `unit_sphere_model` directly to `B = A`.
4. `H2` (Popular Nonzero Difference & 4-AP Discrete Derivative): from `4 * N < |A|^3`,
   `|A|^7 ≤ N * E_4(A)^2`, and 4-AP-freeness of `A`, extracts a positive shift `t ∈ [1, N]` such
   that the discrete derivative `A_t = {a ∈ A : a + t ∈ A}` satisfies `|A|^3 < 4 * N * |A_t|^2`
   and `∀ a ∈ A_t, a + 2 * t ∉ A_t`.
5. `derivative_linear_ap3_model`: unconditionally resolves `T(A_t) ≤ 4 * |A_t|` inside `main` with
   `K = 20` using `|A|^3 < 4 * N * |A_t|^2`, isolating the super-Behrend, super-linear derivative
   3-AP regime `4 * |A_t| < T(A_t)` in `H1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1

open Finset Erdos142

/-- Super-Behrend (`(r 3 N)^2 < N * |A|`) lattice-model extraction equipped with a dense
`2t`-difference-free discrete derivative slice `A_t = {a ∈ A : a + t ∈ A}` whose internal 3-AP
count exceeds `4 * |A_t|`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (t : ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ u M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (u + 1) (u + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    4 * N < A.card ^ 3 →
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    t ∈ Finset.Icc 1 N →
    A.card ^ 3 < 4 * N * (A.filter (fun a => a + t ∈ A)).card ^ 2 →
    (∀ a ∈ A.filter (fun a => a + t ∈ A),
      a + 2 * t ∉ A.filter (fun a => a + t ∈ A)) →
    4 * (A.filter (fun a => a + t ∈ A)).card <
      (((A.filter (fun a => a + t ∈ A)) ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A.filter (fun a => a + t ∈ A) ∧
          p.1 + 2 * p.2 ∈ A.filter (fun a => a + t ∈ A))).card →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a s : ℕ, 0 < s → a ∈ B → a + s ∈ B → a + 2 * s ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * s) i = 2 * φ (a + s) i) → (a, s) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        K * N * B.card ^ 3

/-- Popular nonzero difference and 4-AP discrete derivative theorem: high additive quadruple
energy `|A|^7 ≤ N * E_4(A)^2` with `4 * N < |A|^3` and 4-AP-freeness yields a positive shift
`t ∈ [1, N]` whose discrete derivative `A_t = {a ∈ A : a + t ∈ A}` has `|A|^3 < 4 * N * |A_t|^2`
and avoids difference `2 * t`. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    4 * N < A.card ^ 3 →
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
    ∃ t ∈ Finset.Icc 1 N,
      A.card ^ 3 < 4 * N * (A.filter (fun a => a + t ∈ A)).card ^ 2 ∧
      ∀ a ∈ A.filter (fun a => a + t ∈ A),
        a + 2 * t ∉ A.filter (fun a => a + t ∈ A)

lemma unit_sphere_model {N : ℕ} {B : Finset ℕ} (E : Finset (ℕ × ℕ))
    (hBsub : B ⊆ Finset.Icc 1 N) (hBne : B.Nonempty)
    (hcover : ∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B → (a, t) ∈ E) :
    ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      (B.image (fun x => ∑ i, (φ x i) ^ 2)).card = 1 := by
  classical
  let φ : ℕ → Fin N → ℤ := fun x i => if i.val + 1 = x then 1 else 0
  have hnorm : ∀ x ∈ B, (∑ i : Fin N, (φ x i) ^ 2) = 1 := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hBsub hx)
    have hlt : x - 1 < N := by omega
    rw [Finset.sum_eq_single ⟨x - 1, hlt⟩]
    · dsimp only [φ]
      rw [if_pos (by omega)]
      norm_num
    · intro i _ hi
      have hne : i.val + 1 ≠ x := by
        intro heq
        apply hi
        ext
        dsimp only
        omega
      dsimp only [φ]
      rw [if_neg hne]
      norm_num
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨N, φ, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxI := Finset.mem_Icc.mp (hBsub hx)
    have hlt : x - 1 < N := by omega
    have hev := congrFun hxy ⟨x - 1, hlt⟩
    dsimp only [φ] at hev
    rw [if_pos (by omega)] at hev
    split_ifs at hev with hy_eq
    · omega
    · norm_num at hev
  · intro a t ht h0 h1 h2 _
    exact hcover a t ht h0 h1 h2
  · have himg : B.image (fun x => ∑ i : Fin N, (φ x i) ^ 2) = {1} := by
      ext z
      rw [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hnorm x hx
      · rintro rfl
        obtain ⟨x, hx⟩ := hBne
        exact ⟨x, hx, hnorm x hx⟩
    rw [himg, Finset.card_singleton]

lemma exists_max_ap3_free (N : ℕ) :
    ∃ D : Finset ℕ, D ⊆ Finset.Icc 1 N ∧ (D : Set ℕ).IsAPOfLengthFree 3 ∧
      D.card = Erdos142.r 3 N := by
  classical
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree 3, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro S hs hap
    have he : S = ∅ := Set.subset_empty_iff.mp (by simpa using hs)
    subst S
    obtain ⟨_, _, hc, _⟩ := hap
    simp at hc
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨D, hDsub, hDfree, hDcard⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨D, hDsub, hDfree, hDcard⟩

lemma no_ap3_of_free {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 3)
    {u t : ℕ} (ht : 0 < t) (h0 : u ∈ D) (h1 : u + t ∈ D) (h2 : u + 2 * t ∈ D) : False := by
  let f : ℕ → ℕ := fun i => u + i * t
  let T : Finset ℕ := (Finset.range 3).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {u + n • t | (n : ℕ) (_ : (n : ℕ∞) < (3 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 3 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (D : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi3 : i < 3 := Finset.mem_range.mp hi
    interval_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
  have hk : (1 : ℕ∞) < (3 : ℕ∞) := by norm_num
  exact hk.not_ge (hD _ hsub ⟨u, t, by simp [hcard], hT⟩)

lemma reflected_translate_unit_model {N : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty)
    (hbeh : N * A.card ≤ (Erdos142.r 3 N) ^ 2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        4 * N * B.card ^ 3 := by
  classical
  obtain ⟨D, hDsub, hDfree, hDcard⟩ := exists_max_ap3_free N
  have hApos : 0 < A.card := Finset.card_pos.mpr hAne
  have hDpos : 0 < D.card := by
    by_contra h0
    have hd0 : D.card = 0 := by omega
    rw [← hDcard, hd0] at hbeh
    nlinarith
  let B : ℕ → Finset ℕ := fun s => A.filter (fun a => a ≤ s ∧ s - a ∈ D)
  have hsum_eq : ∑ s ∈ Finset.Icc 2 (2 * N), (B s).card = A.card * D.card := by
    rw [← Finset.card_product]
    have hmaps : ∀ p ∈ A ×ˢ D, p.1 + p.2 ∈ Finset.Icc 2 (2 * N) := by
      intro p hp
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp hp
      have haI := Finset.mem_Icc.mp (hA ha)
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2)
      (t := Finset.Icc 2 (2 * N)) hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.card_nbij' (fun a => (a, s - a)) (fun p => p.1) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨haA, has, hsd⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hsd⟩, by dsimp only; omega⟩
    · intro p hp
      obtain ⟨hpAD, hps⟩ := Finset.mem_filter.mp hp
      dsimp only at hps ⊢
      obtain ⟨haA, _⟩ := Finset.mem_product.mp hpAD
      refine Finset.mem_filter.mpr ⟨haA, by omega, ?_⟩
      have heq : s - p.1 = p.2 := by omega
      rwa [heq]
    · intro a _; rfl
    · intro p hp
      have hps : p.1 + p.2 = s := (Finset.mem_filter.mp hp).2
      ext <;> simp <;> omega
  have hIne : (Finset.Icc 2 (2 * N)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨s, _, hsmax⟩ := Finset.exists_max_image (Finset.Icc 2 (2 * N)) (fun t => (B t).card) hIne
  have hIcard : (Finset.Icc 2 (2 * N)).card ≤ 2 * N := by
    rw [Nat.card_Icc]
    omega
  have hprod_le : A.card * D.card ≤ 2 * N * (B s).card := by
    calc A.card * D.card
        = ∑ t ∈ Finset.Icc 2 (2 * N), (B t).card := hsum_eq.symm
      _ ≤ ∑ _t ∈ Finset.Icc 2 (2 * N), (B s).card := Finset.sum_le_sum fun t ht => hsmax t ht
      _ = (Finset.Icc 2 (2 * N)).card * (B s).card := by simp
      _ ≤ 2 * N * (B s).card := Nat.mul_le_mul_right _ hIcard
  have hBs_pos : 0 < (B s).card := by
    have hpos : 0 < A.card * D.card := Nat.mul_pos hApos hDpos
    have : 0 < 2 * N * (B s).card := lt_of_lt_of_le hpos hprod_le
    exact Nat.pos_of_mul_pos_left this
  have hBs_ne : (B s).Nonempty := Finset.card_pos.mp hBs_pos
  have hBs_free : ∀ a t : ℕ, 0 < t → a ∈ B s → a + t ∈ B s → a + 2 * t ∈ B s → False := by
    intro a t ht h0 h1 h2
    obtain ⟨_, _, hd0⟩ := Finset.mem_filter.mp h0
    obtain ⟨_, _, hd1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hd2⟩ := Finset.mem_filter.mp h2
    have e1 : (s - (a + 2 * t)) + t = s - (a + t) := by omega
    have e2 : (s - (a + 2 * t)) + 2 * t = s - a := by omega
    exact no_ap3_of_free hDfree ht hd2 (by rwa [e1]) (by rwa [e2])
  have hcube_le : A.card ^ 3 ≤ 4 * N * (B s).card ^ 2 := by
    rw [← hDcard] at hbeh
    have hmul : N * A.card ^ 3 ≤ N * (4 * N * (B s).card ^ 2) := by
      calc N * A.card ^ 3
          = A.card ^ 2 * (N * A.card) := by ring
        _ ≤ A.card ^ 2 * D.card ^ 2 := Nat.mul_le_mul_left (A.card ^ 2) hbeh
        _ = (A.card * D.card) ^ 2 := by ring
        _ ≤ (2 * N * (B s).card) ^ 2 := Nat.pow_le_pow_left hprod_le 2
        _ = N * (4 * N * (B s).card ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hN
  have hBs_subA : B s ⊆ A := Finset.filter_subset _ _
  obtain ⟨d, φ, hinj, hbad, hpal⟩ := unit_sphere_model (∅ : Finset (ℕ × ℕ))
    (hBs_subA.trans hA) hBs_ne (fun a t ht h0 h1 h2 => (hBs_free a t ht h0 h1 h2).elim)
  refine ⟨B s, hBs_subA, hBs_ne, d, φ, ∅, hinj, hbad, ?_⟩
  rw [hpal, one_pow, mul_one, Finset.card_empty, add_zero]
  calc A.card ^ 3 * (B s).card
      ≤ (4 * N * (B s).card ^ 2) * (B s).card := Nat.mul_le_mul_right _ hcube_le
    _ = 4 * N * (B s).card ^ 3 := by ring

lemma linear_ap3_unit_model {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty)
    (hTA : ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ 10 * N) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        11 * N * B.card ^ 3 := by
  classical
  let E : Finset (ℕ × ℕ) := (A ×ˢ Finset.Icc 1 N).filter
    (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  have hcover : ∀ a t : ℕ, 0 < t → a ∈ A → a + t ∈ A → a + 2 * t ∈ A → (a, t) ∈ E := by
    intro a t ht h0 h1 h2
    have hhi : a + 2 * t ≤ N := (Finset.mem_Icc.mp (hA h2)).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨h0, Finset.mem_Icc.mpr ⟨ht, by omega⟩⟩, h1, h2⟩
  obtain ⟨d, φ, hinj, hbad, hpal⟩ := unit_sphere_model E hA hAne hcover
  refine ⟨A, Subset.rfl, hAne, d, φ, E, hinj, hbad, ?_⟩
  rw [hpal, one_pow, mul_one]
  have hA_le_N : A.card ≤ N := by simpa using Finset.card_le_card hA
  have hsum_le : A.card + E.card ≤ 11 * N := by
    dsimp only [E]
    omega
  calc A.card ^ 3 * (A.card + E.card)
      ≤ A.card ^ 3 * (11 * N) := Nat.mul_le_mul_left _ hsum_le
    _ = 11 * N * A.card ^ 3 := by ring

lemma derivative_linear_ap3_model {N t : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (hcube : 4 * N < A.card ^ 3)
    (hdens : A.card ^ 3 < 4 * N * (A.filter (fun a => a + t ∈ A)).card ^ 2)
    (hTAt : (((A.filter (fun a => a + t ∈ A)) ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A.filter (fun a => a + t ∈ A) ∧
        p.1 + 2 * p.2 ∈ A.filter (fun a => a + t ∈ A))).card ≤
      4 * (A.filter (fun a => a + t ∈ A)).card) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a s : ℕ, 0 < s → a ∈ B → a + s ∈ B → a + 2 * s ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * s) i = 2 * φ (a + s) i) → (a, s) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        20 * N * B.card ^ 3 := by
  classical
  let At : Finset ℕ := A.filter (fun a => a + t ∈ A)
  let E : Finset (ℕ × ℕ) := (At ×ˢ Finset.Icc 1 N).filter
    (fun p => p.1 + p.2 ∈ At ∧ p.1 + 2 * p.2 ∈ At)
  have hAt_sub : At ⊆ A := Finset.filter_subset _ _
  have hAt_pos : 0 < At.card := by
    by_contra h0
    have hz : At.card = 0 := by omega
    dsimp only [At] at hz
    rw [hz] at hdens
    omega
  have hAt_ne : At.Nonempty := Finset.card_pos.mp hAt_pos
  have hcover : ∀ a s : ℕ, 0 < s → a ∈ At → a + s ∈ At → a + 2 * s ∈ At → (a, s) ∈ E := by
    intro a s hs h0 h1 h2
    have hhi : a + 2 * s ≤ N := (Finset.mem_Icc.mp (hA (hAt_sub h2))).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨h0, Finset.mem_Icc.mpr ⟨hs, by omega⟩⟩, h1, h2⟩
  obtain ⟨d, φ, hinj, hbad, hpal⟩ := unit_sphere_model E (hAt_sub.trans hA) hAt_ne hcover
  refine ⟨At, hAt_sub, hAt_ne, d, φ, E, hinj, hbad, ?_⟩
  rw [hpal, one_pow, mul_one]
  have hsum_le : At.card + E.card ≤ 5 * At.card := by
    dsimp only [At, E] at hTAt ⊢
    omega
  calc A.card ^ 3 * (At.card + E.card)
      ≤ (4 * N * At.card ^ 2) * (5 * At.card) :=
        Nat.mul_le_mul (Nat.le_of_lt hdens) hsum_le
    _ = 20 * N * At.card ^ 3 := by ring

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H1 := by
  rintro ⟨K₁, h1⟩ h2
  refine ⟨max 20 K₁, fun N A hN hA hfree hflat hT hsum hcube henergy => ?_⟩
  have hAne : A.Nonempty := by
    have hpos : 0 < A.card ^ 3 := lt_trans (by omega : 0 < 4 * N) hcube
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos)
  by_cases hbeh : N * A.card ≤ (Erdos142.r 3 N) ^ 2
  · obtain ⟨B, hBA, hBne, d, φ, E, hinj, hbad, hcost⟩ :=
      reflected_translate_unit_model hN hA hAne hbeh
    have h4 : 4 ≤ max 20 K₁ := (by decide : 4 ≤ 20).trans (le_max_left 20 K₁)
    exact ⟨B, hBA, hBne, d, φ, E, hinj, hbad,
      hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4))⟩
  · by_cases hTA : ((A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ 10 * N
    · obtain ⟨B, hBA, hBne, d, φ, E, hinj, hbad, hcost⟩ :=
        linear_ap3_unit_model hA hAne hTA
      have h11 : 11 ≤ max 20 K₁ := (by decide : 11 ≤ 20).trans (le_max_left 20 K₁)
      exact ⟨B, hBA, hBne, d, φ, E, hinj, hbad,
        hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h11))⟩
    · obtain ⟨t, htI, hdens, hno2t⟩ := h2 N A hN hA hfree hcube henergy
      by_cases hTAt : (((A.filter (fun a => a + t ∈ A)) ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ∈ A.filter (fun a => a + t ∈ A) ∧
            p.1 + 2 * p.2 ∈ A.filter (fun a => a + t ∈ A))).card ≤
          4 * (A.filter (fun a => a + t ∈ A)).card
      · obtain ⟨B, hBA, hBne, d, φ, E, hinj, hbad, hcost⟩ :=
          derivative_linear_ap3_model hN hA hcube hdens hTAt
        exact ⟨B, hBA, hBne, d, φ, E, hinj, hbad,
          hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left 20 K₁)))⟩
      · obtain ⟨B, hBA, hBne, d, φ, E, hinj, hbad, hcost⟩ :=
          h1 N A t hN hA hfree hflat (lt_of_not_ge hTA) hsum hcube henergy
            (lt_of_not_ge hbeh) htI hdens hno2t (lt_of_not_ge hTAt)
        exact ⟨B, hBA, hBne, d, φ, E, hinj, hbad,
          hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 20 K₁)))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1
