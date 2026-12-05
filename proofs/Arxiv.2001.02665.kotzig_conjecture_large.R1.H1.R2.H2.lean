import OMAReductions.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R2
import Mathlib

/-!
The Case A rainbow matching lemma of Montgomery, Pokrovskiy and Sudakov.
Fourth moments give cut estimates for the vertex and colour reservoirs.
A maximum matching in the first vertex reservoir has small deficiency by
alternating-path switches. Repletion and the independent reserves give one
more alternating path for each unit of the deficiency.
-/

namespace OMA.CaseAFinishing

noncomputable section

open Finset Fin.NatCast
open scoped BigOperators Classical


private def mean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * f ω

private theorem mean_sum {Ω ι : Type*} [Fintype Ω]
    (w : Ω → ℝ) (A : Finset ι) (f : ι → Ω → ℝ) :
    mean w (fun ω => ∑ i ∈ A, f i ω) = ∑ i ∈ A, mean w (f i) := by
  simp only [mean, mul_sum]
  exact sum_comm

private theorem mean_le {Ω : Type*} [Fintype Ω] {w f g : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (h : ∀ ω, f ω ≤ g ω) : mean w f ≤ mean w g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)

private def bit {ι : Type*} (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 1 else 0

private theorem bit_bounds {ι : Type*} (A : Finset ι) (i : ι) :
    0 ≤ bit A i ∧ bit A i ≤ 1 := by unfold bit; split <;> norm_num

private theorem bernoulli_superset {ι : Type*} (U S : Finset ι) (hSU : S ⊆ U) (p : ℝ) :
    ∑ A ∈ U.powerset with S ⊆ A, p ^ A.card * (1 - p) ^ (U.card - A.card) =
      p ^ S.card := by
  have heq : U.powerset.filter (S ⊆ ·) = (U \ S).powerset.image (S ∪ ·) := by
    ext A
    simp only [mem_filter, mem_powerset, mem_image, subset_sdiff]
    constructor
    · rintro ⟨hAU, hSA⟩
      exact ⟨A \ S, ⟨sdiff_subset.trans hAU, disjoint_sdiff_self_left⟩,
        union_sdiff_of_subset hSA⟩
    · rintro ⟨B, ⟨hBU, _⟩, rfl⟩
      exact ⟨union_subset hSU hBU, subset_union_left⟩
  rw [heq, sum_image]
  · have hsum : ∑ B ∈ (U \ S).powerset, p ^ B.card * (1 - p) ^ ((U \ S).card - B.card) = 1 := by
      have h := Finset.prod_add (s := U \ S) (f := fun _ => p) (g := fun _ => 1 - p)
      calc
        _ = ∑ B ∈ (U \ S).powerset, (∏ _ ∈ B, p) * ∏ _ ∈ (U \ S) \ B, (1 - p) :=
          sum_congr rfl (fun B hB => by
            rw [prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp hB)])
        _ = 1 := by rw [← h]; simp
    conv_rhs => rw [← mul_one (p ^ S.card), ← hsum, mul_sum]
    refine sum_congr rfl fun B hB => ?_
    have hdis := (subset_sdiff.mp (mem_powerset.mp hB)).2.symm
    rw [card_union_of_disjoint hdis, pow_add, card_sdiff_of_subset hSU]
    rw [Nat.sub_sub]
    ring
  · intro B hB B' hB' h
    have hB := (subset_sdiff.mp (mem_powerset.mp hB)).2
    have hB' := (subset_sdiff.mp (mem_powerset.mp hB')).2
    simpa [union_sdiff_cancel_left hB.symm, union_sdiff_cancel_left hB'.symm] using
      congrArg (· \ S) h

private theorem mean_group {Ω α : Type*} [Fintype Ω]
    (w : Ω → ℝ) (A : Finset α) (g : Ω → α)
    (hg : ∀ ω, g ω ∈ A) (f : α → ℝ) :
    mean w (f ∘ g) = ∑ a ∈ A, (∑ ω with g ω = a, w ω) * f a := by
  unfold mean
  rw [← sum_fiberwise_of_maps_to (g := g) (t := A) (fun ω _ => hg ω)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun ω hω => by rw [Function.comp_apply, (mem_filter.mp hω).2]

private theorem mean_subset_of_law {Ω ι : Type*} [Fintype Ω] {w : Ω → ℝ}
    {U : Finset ι} {R : Ω → Finset ι} {p : ℝ} (hR : ∀ ω, R ω ⊆ U)
    (law : ∀ A ⊆ U, ∑ ω with R ω = A, w ω =
      p ^ A.card * (1 - p) ^ (U.card - A.card))
    (S : Finset ι) (hS : S ⊆ U) :
    mean w (fun ω => bit (R ω).powerset S) = p ^ S.card := by
  change mean w ((fun A : Finset ι => bit A.powerset S) ∘ R) = _
  rw [mean_group w U.powerset R (fun ω => mem_powerset.mpr (hR ω))]
  rw [← bernoulli_superset U S hS p, sum_filter]
  refine sum_congr rfl fun A hA => ?_
  by_cases h : S ⊆ A
  · simp only [bit, mem_powerset, if_pos h, mul_one]
    convert law A (mem_powerset.mp hA) using 2
    ext ω
    simp
  · simp [bit, h]

private theorem mean_joint_subset_of_law {Ω ι κ : Type*} [Fintype Ω] {w : Ω → ℝ}
    {U : Finset ι} {W : Finset κ} {R : Ω → Finset ι} {T : Ω → Finset κ} {p : ℝ}
    (hR : ∀ ω, R ω ⊆ U) (hT : ∀ ω, T ω ⊆ W)
    (law : ∀ A ⊆ U, ∀ B ⊆ W, ∑ ω with R ω = A ∧ T ω = B, w ω =
      (p ^ A.card * (1 - p) ^ (U.card - A.card)) *
      (p ^ B.card * (1 - p) ^ (W.card - B.card)))
    (S : Finset ι) (L : Finset κ) (hS : S ⊆ U) (hL : L ⊆ W) :
    mean w (fun ω => bit (R ω).powerset S * bit (T ω).powerset L) = p ^ S.card * p ^ L.card := by
  change mean w ((fun A : Finset ι × Finset κ =>
    bit A.1.powerset S * bit A.2.powerset L) ∘ fun ω => (R ω, T ω)) = _
  rw [mean_group w (U.powerset ×ˢ W.powerset) _ (fun ω =>
    mem_product.mpr ⟨mem_powerset.mpr (hR ω), mem_powerset.mpr (hT ω)⟩), sum_product]
  rw [← bernoulli_superset U S hS p, ← bernoulli_superset W L hL p, sum_filter, sum_filter, sum_mul]
  refine sum_congr rfl fun A hA => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B hB => ?_
  simp only [Prod.mk.injEq]
  rw [law A (mem_powerset.mp hA) B (mem_powerset.mp hB)]
  simp only [bit, mem_powerset]
  split <;> split <;> simp_all [mul_assoc, mul_comm, mul_left_comm]

private theorem prod_bit {ι : Type*} (A S : Finset ι) :
    (∏ i ∈ S, bit A i) = bit A.powerset S := by
  by_cases h : S ⊆ A
  · rw [prod_eq_one (fun i hi => by simp [bit, h hi])]
    simp [bit, h]
  · obtain ⟨i, hi, hni⟩ := not_subset.mp h
    rw [prod_eq_zero hi (by simp [bit, hni])]
    simp [bit, show ¬ S ⊆ A from fun h => hni (h hi)]

private def containsMoments {Ω ι : Type*} [Fintype Ω] (w : Ω → ℝ)
    (R : Ω → Finset ι) (U : Finset ι) (p : ℝ) :=
  ∀ S ⊆ U, mean w (fun ω => ∏ i ∈ S, bit (R ω) i) = p ^ S.card

private theorem moment_of_law {Ω ι : Type*} [Fintype Ω] {w : Ω → ℝ}
    {U : Finset ι} {R : Ω → Finset ι} {p : ℝ} (hR : ∀ ω, R ω ⊆ U)
    (law : ∀ A ⊆ U, ∑ ω with R ω = A, w ω =
      p ^ A.card * (1 - p) ^ (U.card - A.card)) : containsMoments w R U p := by
  intro S hS
  simpa only [prod_bit] using mean_subset_of_law hR law S hS

private theorem mean_mul_indicator_centered {Ω ι : Type*} [Fintype Ω] {w : Ω → ℝ}
    {R : Ω → Finset ι} {U T : Finset ι} {p : ℝ} (h : containsMoments w R U p)
    {i : ι} (hi : i ∈ U) (hTU : T ⊆ U) (hit : i ∉ T) :
    mean w (fun ω => (bit (R ω) i - p) * ∏ j ∈ T, bit (R ω) j) = 0 := by
  have eq : mean w (fun ω => (bit (R ω) i - p) * ∏ j ∈ T, bit (R ω) j) =
      mean w (fun ω => ∏ j ∈ insert i T, bit (R ω) j) -
        p * mean w (fun ω => ∏ j ∈ T, bit (R ω) j) := by
    simp only [mean, prod_insert hit, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    ring
  rw [eq, h _ (insert_subset hi hTU), h _ hTU, card_insert_of_notMem hit, pow_succ]
  ring

-- A product of centered indicators has mean zero if one index occurs exactly once.
private theorem mean_centered_singleton {Ω ι : Type*} [Fintype Ω] {w : Ω → ℝ}
    {R : Ω → Finset ι} {U : Finset ι} {p : ℝ} (h : containsMoments w R U p)
    {i : ι} (hi : i ∈ U) (L : List ι) (hL : ∀ j ∈ L, j ∈ U ∧ j ≠ i) :
    mean w (fun ω => (bit (R ω) i - p) * (L.map fun j => bit (R ω) j - p).prod) = 0 := by
  suffices hh : ∀ T : Finset ι, T ⊆ U → i ∉ T →
    mean w (fun ω => ((bit (R ω) i - p) * ∏ j ∈ T, bit (R ω) j) *
      (L.map fun j => bit (R ω) j - p).prod) = 0 by
    simpa using hh ∅ (empty_subset _) (notMem_empty _)
  induction L with
  | nil =>
    intro T hTU hiT
    simpa using mean_mul_indicator_centered h hi hTU hiT
  | cons j L ih =>
    intro T hTU hiT
    have hj := hL j (by simp)
    have hL' : ∀ k ∈ L, k ∈ U ∧ k ≠ i := fun k hk => hL k (by simp [hk])
    have h1 := ih hL' (insert j T) (insert_subset hj.1 hTU) (by simp [Ne.symm hj.2, hiT])
    have h2 := ih hL' T hTU hiT
    have hprod (A : Finset ι) :
        (∏ k ∈ insert j T, bit A k) = bit A j * ∏ k ∈ T, bit A k := by
      rw [prod_bit, prod_bit]
      simp only [bit, mem_powerset, insert_subset_iff]
      by_cases hj : j ∈ A <;> by_cases ht : T ⊆ A <;> simp_all
    simp only [mean, hprod, List.map_cons, List.prod_cons] at h1 h2 ⊢
    calc
      _ = (∑ ω, w ω * ((bit (R ω) i - p) * (bit (R ω) j * ∏ k ∈ T, bit (R ω) k) *
                (List.map (fun k => bit (R ω) k - p) L).prod)) -
              p * ∑ ω, w ω * ((bit (R ω) i - p) * (∏ k ∈ T, bit (R ω) k) *
                (List.map (fun k => bit (R ω) k - p) L).prod) := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun ω _ => ?_
          ring
      _ = 0 := by rw [h1, h2]; ring

private def centered {ι : Type*} (U R : Finset ι) (p : ℝ) (i : ι) : ℝ :=
  if i ∈ U then bit R i - p else 0

private theorem abs_centered_le {ι : Type*} (U R : Finset ι) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (i : ι) : |centered U R p i| ≤ 1 := by
  have h := bit_bounds R i
  unfold centered
  split
  · rw [abs_le]
    constructor <;> linarith
  · norm_num

private theorem mean_centered_four {Ω ι : Type*} [Fintype Ω] {w : Ω → ℝ}
    {R : Ω → Finset ι} {U : Finset ι} {p : ℝ} (h : containsMoments w R U p)
    {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    mean w (fun ω => centered U (R ω) p i * centered U (R ω) p j *
      (centered U (R ω) p k * centered U (R ω) p l)) = 0 := by
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> by_cases hk : k ∈ U <;>
      by_cases hl : l ∈ U
  all_goals try (simp [mean, centered, hi, hj, hk, hl]; done)
  simpa [centered, hi, hj, hk, hl, mul_assoc] using
    mean_centered_singleton h hi [j,k,l] (by simp [hj, hk, hl, hij.symm, hik.symm, hil.symm])

private def energy {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) : ℝ :=
  ∑ a, ∑ b, (∑ y, M a y * M b y) ^ 2

private theorem discrepancy_four {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℝ) (A : Finset α) (B : Finset β) :
    (∑ a ∈ A, ∑ y ∈ B, M a y) ^ 4 ≤ (A.card : ℝ)^2 * (B.card : ℝ)^2 * energy M := by
  have hs : (∑ a ∈ A, ∑ y ∈ B, M a y) ^ 2 ≤
      (B.card : ℝ) * ∑ y, (∑ a ∈ A, M a y)^2 := by
    rw [sum_comm]
    have h := sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun y => ∑ a ∈ A, M a y)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => sq_nonneg _) (by positivity))
  have he : ∑ y, (∑ a ∈ A, M a y)^2 = ∑ bd ∈ A ×ˢ A, ∑ y, M bd.1 y * M bd.2 y := by
    simp only [sum_product, pow_two, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    exact sum_comm
  have hs' := sum_mul_sq_le_sq_mul_sq (A ×ˢ A) (fun _ => (1 : ℝ))
    (fun bd => ∑ y, M bd.1 y * M bd.2 y)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul] at hs'
  have hel : (∑ bd ∈ A ×ˢ A, ∑ y, M bd.1 y * M bd.2 y)^2 ≤
      (A.card : ℝ)^2 * energy M := by
    rw [← pow_two (A.card : ℝ)] at hs'
    apply hs'.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [energy, sum_product]
    apply (sum_le_sum fun a (_ : a ∈ A) =>
      sum_le_sum_of_subset_of_nonneg (subset_univ A) fun b _ _ => sq_nonneg _).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ((∑ a ∈ A, ∑ y ∈ B, M a y)^2)^2 := by ring
    _ ≤ ((B.card : ℝ) * ∑ y, (∑ a ∈ A, M a y)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) hs 2
    _ ≤ _ := by
      rw [mul_pow, he]
      calc _ ≤ (B.card : ℝ)^2 * ((A.card : ℝ)^2 * energy M) :=
            mul_le_mul_of_nonneg_left hel (by positivity)
        _ = _ := by ring

private theorem mean_energy {Ω α β ι : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {w : Ω → ℝ} {U : Finset ι} {R : Ω → Finset ι} {p : ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (ht : ∑ ω, w ω = 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hR : containsMoments w R U p)
    (f : α → β → ι) (hrow : ∀ a, Function.Injective (f a))
    (hcol : ∀ b, Function.Injective (fun a => f a b)) :
    mean w (fun ω => energy (fun a b => centered U (R ω) p (f a b))) ≤
      2 * (Fintype.card α : ℝ)^2 * (Fintype.card β : ℝ)
        + (Fintype.card α : ℝ) * (Fintype.card β : ℝ)^2 := by
  let m (ω : Ω) (a : α) (y : β) := centered U (R ω) p (f a y)
  have hbound (ω : Ω) (a : α) (y : β) : |m ω a y| ≤ 1 := abs_centered_le _ _ hp hp' _
  have hleone (g : Ω → ℝ) (hg : ∀ ω, g ω ≤ 1) : mean w g ≤ 1 := by
    have := mean_le hw hg
    simpa [mean, ht] using this
  have hdiag (a : α) : mean w (fun ω => (∑ y, m ω a y * m ω a y)^2) ≤
      (Fintype.card β : ℝ)^2 := by
    have hh : ∀ ω, (∑ y, m ω a y * m ω a y)^2 ≤ (Fintype.card β : ℝ)^2 := by
      intro ω
      apply pow_le_pow_left₀ (sum_nonneg fun y _ => mul_self_nonneg _) _ 2
      simpa using (sum_le_sum (s := (univ : Finset β)) (fun y _ => show m ω a y * m ω a y ≤ 1 by
        calc _ = |m ω a y|^2 := by rw [sq_abs, pow_two]
          _ ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hbound ω a y) 2))
    exact (mean_le hw hh).trans_eq (by simp [mean, ← sum_mul, ht])
  have hoff (a b : α) (hab : a ≠ b) :
      mean w (fun ω => (∑ y, m ω a y * m ω b y)^2) ≤ 2 * (Fintype.card β : ℝ) := by
    simp only [pow_two, sum_mul_sum, mean_sum]
    calc
      _ ≤ ∑ y : β, (2 : ℝ) := by
        refine sum_le_sum fun y _ => ?_
        let S := (univ : Finset β).filter fun z => f a y = f a z ∨ f a y = f b z
        have hcard : S.card ≤ 2 := by
          let T := (univ : Finset β).filter fun z => f a y = f b z
          have hT : T.card ≤ 1 := by
            rw [card_le_one]
            intro z hz z' hz'
            exact hrow b ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
          calc S.card ≤ (insert y T).card := card_le_card (by
                  intro z hz
                  rcases (mem_filter.mp hz).2 with h | h
                  · exact mem_insert.mpr (.inl (hrow a h).symm)
                  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩))
            _ ≤ 2 := (card_insert_le _ _).trans (by omega)
        calc
          _ = ∑ z ∈ S, mean w (fun ω => m ω a y * m ω b y * (m ω a z * m ω b z)) := by
            symm
            apply sum_subset (subset_univ _)
            intro z _ hz
            have hz' : f a y ≠ f a z ∧ f a y ≠ f b z := by simpa [S] using hz
            exact mean_centered_four hR (fun hh => hab (hcol y hh)) hz'.1 hz'.2
          _ ≤ ∑ _z ∈ S, (1 : ℝ) := by
            refine sum_le_sum fun z _ => hleone _ fun ω => ?_
            apply le_trans (le_abs_self _)
            simp only [abs_mul]
            calc
              _ ≤ (1 : ℝ) * 1 := mul_le_mul
                (by simpa using mul_le_mul (hbound ω a y) (hbound ω b y) (abs_nonneg _) (by norm_num))
                (by simpa using mul_le_mul (hbound ω a z) (hbound ω b z) (abs_nonneg _) (by norm_num))
                (by positivity) (by norm_num)
              _ = 1 := by norm_num
          _ ≤ 2 := by simpa using (show (S.card : ℝ) ≤ 2 by exact_mod_cast hcard)
      _ = _ := by simp [mul_comm]
  unfold energy
  simp only [mean_sum]
  calc
    _ ≤ ∑ a : α, ∑ b : α, ((if b = a then (Fintype.card β : ℝ)^2 else 0) +
        2 * (Fintype.card β : ℝ)) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases h : b = a
      · subst b
        simpa using (hdiag a).trans (le_add_of_nonneg_right (by positivity))
      · simpa [h] using hoff a b (Ne.symm h)
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, nsmul_eq_mul, card_univ]
      ring_nf
      exact le_rfl

private theorem mean_four_sum {Ω ι : Type*} [Fintype Ω] {w : Ω → ℝ}
    {U : Finset ι} {R : Ω → Finset ι} {p : ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (ht : ∑ ω, w ω = 1) (hp : 0 ≤ p) (hp' : p ≤ 1) (hR : containsMoments w R U p) :
    mean w (fun ω => (∑ i ∈ U, centered U (R ω) p i)^4) ≤ 3 * (U.card : ℝ)^2 := by
  let m (ω : Ω) (i : ι) := centered U (R ω) p i
  have h1 (i j k l : ι) : mean w (fun ω => m ω i * m ω j * (m ω k * m ω l)) ≤ 1 := by
    refine (mean_le hw (g := fun _ => 1) fun ω => ?_).trans_eq (by simp [mean, ht])
    apply (le_abs_self _).trans
    simp only [abs_mul]
    have h (a : ι) : |m ω a| ≤ 1 := abs_centered_le _ _ hp hp' _
    exact mul_le_one₀ (mul_le_one₀ (h i) (abs_nonneg _) (h j)) (by positivity)
      (mul_le_one₀ (h k) (abs_nonneg _) (h l))
  have hz (i j k l : ι) (hij : ¬ (i = j ∧ k = l))
      (hik : ¬ (i = k ∧ j = l)) (hil : ¬ (i = l ∧ j = k)) :
      mean w (fun ω => m ω i * m ω j * (m ω k * m ω l)) = 0 := by
    by_cases h : i = j
    · have hkl : k ≠ l := fun he => hij ⟨h, he⟩
      by_cases hki : k = i
      · have ho : l ≠ i := fun e => hkl (hki.trans e.symm)
        simpa [m, mul_comm, mul_left_comm, mul_assoc] using
          mean_centered_four hR ho (fun e => ho (e.trans h.symm)) (Ne.symm hkl)
      · simpa [m, mul_comm, mul_left_comm, mul_assoc] using
          mean_centered_four hR hki (fun e => hki (e.trans h.symm)) hkl
    by_cases h' : i = k
    · have hjl : j ≠ l := fun he => hik ⟨h', he⟩
      simpa [m, mul_comm, mul_left_comm, mul_assoc] using
        mean_centered_four hR (Ne.symm h) (hjl) (fun e => h (h'.trans e.symm))
    by_cases h'' : i = l
    · have hjk : j ≠ k := fun he => hil ⟨h'', he⟩
      simpa [m, mul_comm, mul_left_comm, mul_assoc] using
        mean_centered_four hR (Ne.symm h) hjk (fun e => h (h''.trans e.symm))
    · exact mean_centered_four hR h h' h''
  have hex (f : ι → ℝ) :
      (∑ i ∈ U, f i)^4 = ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, ∑ l ∈ U,
        f i * f j * (f k * f l) := by
    rw [show (4 : ℕ) = 2 * 2 by omega, pow_mul]
    simp only [pow_two]
    rw [show (∑ i ∈ U, f i) * (∑ i ∈ U, f i) =
      ∑ i ∈ U, ∑ j ∈ U, f i * f j from sum_mul_sum ..]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  simp only [hex, mean_sum]
  calc
    _ ≤ ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, ∑ l ∈ U,
        ((if i = j then (if k = l then (1:ℝ) else 0) else 0) +
         (if i = k then (if j = l then 1 else 0) else 0) +
         (if i = l then (if j = k then 1 else 0) else 0)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
        sum_le_sum fun l _ => ?_
      by_cases hij : i = j ∧ k = l
      · rcases hij with ⟨rfl, rfl⟩
        by_cases h : i = k
        · exact (h1 i i k k).trans (by simp [h])
        · simpa [h] using h1 i i k k
      by_cases hik : i = k ∧ j = l
      · rcases hik with ⟨rfl, rfl⟩
        have := h1 i j i j
        have h : i ≠ j := fun h => hij ⟨h, h⟩
        simpa [h] using this
      by_cases hil : i = l ∧ j = k
      · rcases hil with ⟨rfl, rfl⟩
        have := h1 i j j i
        have h : i ≠ j := fun h => hik ⟨h, h.symm⟩
        simpa [h] using this
      rw [hz i j k l hij hik hil]
      split_ifs <;> simp_all
    _ = _ := by
      have ha (i : ι) (hi : i ∈ U) :
          (∑ j ∈ U, ∑ k ∈ U, ∑ l ∈ U,
            if i = j then (if k = l then (1:ℝ) else 0) else 0) = U.card := by
        simp_rw [sum_ite_irrel]
        simp only [sum_const_zero, sum_ite_eq, if_pos hi]
        refine (sum_congr rfl (g := fun _ => (1 : ℝ)) fun _ hk => ?_).trans ?_
        · simp [hk]
        · simp
      have hb (i : ι) (hi : i ∈ U) :
          (∑ j ∈ U, ∑ k ∈ U, ∑ l ∈ U,
            if i = k then (if j = l then (1:ℝ) else 0) else 0) = U.card := by
        refine (sum_congr rfl (g := fun _ => (1 : ℝ)) fun _ hk => ?_).trans ?_
        · simp [sum_ite_irrel, sum_ite_eq, hi, hk]
        · simp
      have hc (i : ι) (hi : i ∈ U) :
          (∑ j ∈ U, ∑ k ∈ U, ∑ l ∈ U,
            if i = l then (if j = k then (1:ℝ) else 0) else 0) = U.card := by
        refine (sum_congr rfl (g := fun _ => (1 : ℝ)) fun _ hk => ?_).trans ?_
        · simp [sum_ite_eq, hi, hk]
        · simp
      calc _ = ∑ _i ∈ U, (3 * U.card : ℝ) :=
            sum_congr rfl fun i hi => by
              simp only [sum_add_distrib]
              rw [ha i hi, hb i hi, hc i hi]
              ring
        _ = _ := by simp [nsmul_eq_mul]; ring

private theorem centered_card {Ω ι : Type*} [Fintype Ω] (U : Finset ι)
    (R : Ω → Finset ι) (hR : ∀ ω, R ω ⊆ U) (p : ℝ) (ω : Ω) :
    (∑ i ∈ U, centered U (R ω) p i) = ((R ω).card : ℝ) - p * U.card := by
  calc
    _ = ∑ i ∈ U, (bit (R ω) i - p) :=
      sum_congr rfl fun _ hi => by simp [centered, hi]
    _ = _ := by
      rw [sum_sub_distrib]
      simp only [bit, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hR ω),
        sum_const, nsmul_eq_mul, mul_one, mul_comm]

private theorem mean_card_four {Ω ι : Type*} [Fintype Ω] {w : Ω → ℝ}
    {U : Finset ι} {R : Ω → Finset ι} {p : ℝ} (hsub : ∀ ω, R ω ⊆ U)
    (hw : ∀ ω, 0 ≤ w ω) (ht : ∑ ω, w ω = 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hR : containsMoments w R U p) :
    mean w (fun ω => (((R ω).card : ℝ) - p * U.card)^4) ≤ 3 * (U.card : ℝ)^2 := by
  simpa only [centered_card U R hsub p] using mean_four_sum hw ht hp hp' hR

section Matching

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

private abbrev Edge (α β γ : Type*) := α × β × γ

private def lefts (M : Finset (Edge α β γ)) := M.image Prod.fst
private def rights (M : Finset (Edge α β γ)) := M.image (fun e => e.2.1)
private def labels (M : Finset (Edge α β γ)) := M.image (fun e => e.2.2)

private structure Valid (R : Edge α β γ → Prop) (M : Finset (Edge α β γ)) : Prop where
  allowed : ∀ e ∈ M, R e
  leftInj : Set.InjOn (Prod.fst : Edge α β γ → α) ↑M
  rightInj : Set.InjOn (fun e : Edge α β γ => e.2.1) ↑M
  labelInj : Set.InjOn (fun e : Edge α β γ => e.2.2) ↑M

private theorem Valid.mono {R : Edge α β γ → Prop} {M M' : Finset (Edge α β γ)}
    (h : Valid R M) (hsub : M' ⊆ M) : Valid R M' :=
  ⟨fun e he => h.allowed e (hsub he), h.leftInj.mono hsub,
    h.rightInj.mono hsub, h.labelInj.mono hsub⟩

private theorem Valid.card_lefts {R : Edge α β γ → Prop} {M : Finset (Edge α β γ)}
    (h : Valid R M) : (lefts M).card = M.card := card_image_of_injOn h.leftInj

private theorem Valid.card_rights {R : Edge α β γ → Prop} {M : Finset (Edge α β γ)}
    (h : Valid R M) : (rights M).card = M.card := card_image_of_injOn h.rightInj

private theorem Valid.card_labels {R : Edge α β γ → Prop} {M : Finset (Edge α β γ)}
    (h : Valid R M) : (labels M).card = M.card := card_image_of_injOn h.labelInj

private theorem Valid.add {R : Edge α β γ → Prop} {M : Finset (Edge α β γ)}
    (h : Valid R M) {e : Edge α β γ} (he : R e)
    (hx : e.1 ∉ lefts M) (hy : e.2.1 ∉ rights M) (hc : e.2.2 ∉ labels M) :
    Valid R (insert e M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact he
    · exact h.allowed a ha
  all_goals
    intro a ha b hb hab
    simp only [mem_coe, mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · first
      | exact (hx (mem_image.mpr ⟨b, hb, hab.symm⟩)).elim
      | exact (hy (mem_image.mpr ⟨b, hb, hab.symm⟩)).elim
      | exact (hc (mem_image.mpr ⟨b, hb, hab.symm⟩)).elim
    · first
      | exact (hx (mem_image.mpr ⟨a, ha, hab⟩)).elim
      | exact (hy (mem_image.mpr ⟨a, ha, hab⟩)).elim
      | exact (hc (mem_image.mpr ⟨a, ha, hab⟩)).elim
    · first | exact h.leftInj ha hb hab | exact h.rightInj ha hb hab | exact h.labelInj ha hb hab

private theorem largest_matching {R : Edge α β γ → Prop}
    (S : Finset (Edge α β γ)) :
    ∃ M ⊆ S, Valid R M ∧ ∀ M' ⊆ S, Valid R M' → M'.card ≤ M.card := by
  let W := S.powerset.filter (Valid R)
  have he : ∅ ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by constructor <;> simp⟩
  obtain ⟨M, hM, hmax⟩ := W.exists_max_image card ⟨∅, he⟩
  exact ⟨M, mem_powerset.mp (mem_filter.mp hM).1, (mem_filter.mp hM).2,
    fun M' hM' hm => hmax M' (mem_filter.mpr ⟨mem_powerset.mpr hM', hm⟩)⟩

private theorem avoid_image {δ : Type*} [DecidableEq δ] {M T : Finset δ} {f : δ → α} {x : α}
    (hf : Set.InjOn f ↑M) {e : δ} (he : e ∈ M) (hx : f e = x) (hT : e ∈ T) :
    x ∉ (M \ T).image f := by
  intro hm
  obtain ⟨a, ha, heq⟩ := mem_image.mp hm
  have hh := hf (mem_sdiff.mp ha).1 he (heq.trans hx.symm)
  exact (mem_sdiff.mp ha).2 (hh ▸ hT)

private theorem image_insert_rights (M : Finset (Edge α β γ)) (e : Edge α β γ) :
    rights (insert e M) = insert e.2.1 (rights M) := image_insert ..

private theorem image_insert_lefts (M : Finset (Edge α β γ)) (e : Edge α β γ) :
    lefts (insert e M) = insert e.1 (lefts M) := image_insert ..

private theorem image_insert_labels (M : Finset (Edge α β γ)) (e : Edge α β γ) :
    labels (insert e M) = insert e.2.2 (labels M) := image_insert ..

end Matching

section Rotation

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {R : Edge α β γ → Prop} {M : Finset (Edge α β γ)}

private theorem new_mem {e : Edge α β γ} (h : e.1 ∉ lefts M) : e ∉ M :=
  fun he => h (mem_image_of_mem _ he)

private theorem add_one (h : Valid R M) (x : α) (y : β) (c : γ)
    (hx : x ∉ lefts M) (hy : y ∉ rights M) (hc : c ∉ labels M) (he : R (x,y,c)) :
    ∃ M', Valid R M' ∧ M'.card = M.card+1 ∧ lefts M' ⊆ insert x (lefts M) ∧
      labels M' ⊆ insert c (labels M) ∧ rights M' ⊆ insert y (rights M) := by
  refine ⟨insert (x,y,c) M, h.add he hx hy hc, card_insert_of_notMem (new_mem hx), ?_, ?_, ?_⟩
  · rw [image_insert_lefts]
  · rw [image_insert_labels]
  · rw [image_insert_rights]

-- An alternating path through two matched edges replaces them by three edges.
set_option maxHeartbeats 1500000 in
private theorem rotate (h : Valid R M) {a b : Edge α β γ} (ha : a ∈ M) (hb : b ∈ M)
    (hab : a ≠ b) (x : α) (c : γ) (y₁ y₂ y₃ : β) (hx : x ∉ lefts M) (hc : c ∉ labels M)
    (hy₁ : y₁ ∉ rights M) (hy₂ : y₂ ∉ rights M) (hy₃ : y₃ ∉ rights M)
    (h₁₂ : y₁ ≠ y₂) (h₁₃ : y₁ ≠ y₃) (h₂₃ : y₂ ≠ y₃)
    (h₁ : R (x,y₁,a.2.2)) (h₂ : R (a.1,y₂,b.2.2)) (h₃ : R (b.1,y₃,c)) :
    ∃ M', Valid R M' ∧ M'.card = M.card+1 ∧ lefts M' ⊆ insert x (lefts M) ∧
      labels M' ⊆ insert c (labels M) ∧ rights M' ⊆ {y₁,y₂,y₃} ∪ rights M := by
  let T := ({a,b} : Finset (Edge α β γ))
  let M₀ := M \ T
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hsub : M₀ ⊆ M := sdiff_subset
  have hx' : x ∉ lefts M₀ := fun hm => hx (image_subset_image hsub hm)
  have hc' : c ∉ labels M₀ := fun hm => hc (image_subset_image hsub hm)
  have hy₁' : y₁ ∉ rights M₀ := fun hm => hy₁ (image_subset_image hsub hm)
  have hy₂' : y₂ ∉ rights M₀ := fun hm => hy₂ (image_subset_image hsub hm)
  have hy₃' : y₃ ∉ rights M₀ := fun hm => hy₃ (image_subset_image hsub hm)
  have hax : a.1 ∉ lefts M₀ := avoid_image h.leftInj ha rfl haT
  have hbx : b.1 ∉ lefts M₀ := avoid_image h.leftInj hb rfl hbT
  have hac : a.2.2 ∉ labels M₀ := avoid_image h.labelInj ha rfl haT
  have hbc : b.2.2 ∉ labels M₀ := avoid_image h.labelInj hb rfl hbT
  have hax' : a.1 ≠ x := fun he => hx (he ▸ mem_image_of_mem _ ha)
  have hbx' : b.1 ≠ x := fun he => hx (he ▸ mem_image_of_mem _ hb)
  have hxc : b.1 ≠ a.1 := fun he => hab (h.leftInj hb ha he).symm
  have hcc : b.2.2 ≠ a.2.2 := fun he => hab (h.labelInj hb ha he).symm
  have hca : c ≠ a.2.2 := fun he => hc (he.symm ▸ mem_image_of_mem _ ha)
  have hcb : c ≠ b.2.2 := fun he => hc (he.symm ▸ mem_image_of_mem _ hb)
  let e₁ : Edge α β γ := (x,y₁,a.2.2)
  let e₂ : Edge α β γ := (a.1,y₂,b.2.2)
  let e₃ : Edge α β γ := (b.1,y₃,c)
  have hx₂ : e₂.1 ∉ lefts (insert e₁ M₀) := by
    simpa [image_insert_lefts, e₁, e₂, hax', hax]
  have hx₃ : e₃.1 ∉ lefts (insert e₂ (insert e₁ M₀)) := by
    simp [image_insert_lefts, e₁, e₂, e₃, hxc, hbx', hbx]
  have hm₁ := (h.mono hsub).add h₁ hx' hy₁' hac
  have hm₂ := hm₁.add h₂ hx₂
    (by simpa [image_insert_rights, e₁, Ne.symm h₁₂, hy₂'])
    (by simpa [image_insert_labels, e₁, hcc, hbc])
  have hm₃ := hm₂.add h₃ hx₃
    (by simpa [image_insert_rights, e₁, e₂, Ne.symm h₂₃, Ne.symm h₁₃, hy₃'])
    (by simpa [image_insert_labels, e₁, e₂, hca, hcb, hc'])
  refine ⟨insert e₃ (insert e₂ (insert e₁ M₀)), hm₃, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem (new_mem hx₃), card_insert_of_notMem (new_mem hx₂),
      card_insert_of_notMem (new_mem (e := e₁) hx')]
    have hT : T ⊆ M := by simpa [T, insert_subset_iff, ha, hb]
    have hcard : T.card = 2 := by simp [T, hab]
    have hle := card_le_card hT
    dsimp [M₀]
    rw [card_sdiff_of_subset hT, hcard]
    omega
  · simp only [image_insert_lefts, insert_subset_iff, e₁, e₂, e₃]
    exact ⟨mem_insert_of_mem (mem_image_of_mem _ hb), mem_insert_of_mem (mem_image_of_mem _ ha),
      mem_insert_self _ _, (image_subset_image hsub).trans (subset_insert _ _)⟩
  · simp only [image_insert_labels, insert_subset_iff, e₁, e₂, e₃]
    exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_image_of_mem _ hb),
      mem_insert_of_mem (mem_image_of_mem _ ha), (image_subset_image hsub).trans (subset_insert _ _)⟩
  · rw [image_insert_rights, image_insert_rights, image_insert_rights]
    exact insert_subset (by simp [e₃]) (insert_subset (by simp [e₂]) (insert_subset (by simp [e₁])
      ((image_subset_image hsub).trans subset_union_right)))

end Rotation

section Circular

private abbrev Vert (n : ℕ) := Fin (2*n+1)
private def palette (n : ℕ) : Finset ℕ := Icc 1 n
private def colour {n : ℕ} (x y : Vert n) := min (x - y).val (y - x).val
private instance {n : ℕ} : NeZero (2*n+1) := ⟨Nat.succ_ne_zero _⟩

private abbrev step {n : ℕ} (x : Vert n) (c : ℕ) : Vert n := x + (Nat.cast c : Vert n)

private theorem step_inj_left {n : ℕ} (c : ℕ) : Function.Injective (fun x : Vert n => step x c) :=
  fun _ _ => add_right_cancel

private theorem step_inj_right {n : ℕ} (x : Vert n) : Set.InjOn (step x) (palette n) := by
  intro c hc d hd heq
  have hc' : c < 2*n+1 := by have := (mem_Icc.mp hc).2; omega
  have hd' : d < 2*n+1 := by have := (mem_Icc.mp hd).2; omega
  have he : (Nat.cast c : Vert n) = (Nat.cast d : Vert n) := add_left_cancel heq
  have := congrArg Fin.val he
  simpa [Fin.val_natCast, Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hd'] using this

private theorem step_val {n : ℕ} (x : Vert n) {c : ℕ} (hc : c ∈ palette n) :
    (step x c - x).val = c := by
  unfold step
  rw [add_sub_cancel_left]
  rw [Fin.val_natCast, Nat.mod_eq_of_lt]
  have := (mem_Icc.mp hc).2
  omega

private theorem colour_step {n : ℕ} (x : Vert n) {c : ℕ} (hc : c ∈ palette n) :
    colour x (step x c) = c := by
  unfold colour
  rw [step_val x hc]
  have hv := step_val x hc
  have hsum : (x - step x c) + (step x c - x) = 0 := by abel
  have hmod := congrArg Fin.val hsum
  simp only [Fin.val_add, Fin.val_zero, hv] at hmod
  have hb := (x - step x c).isLt
  have hc' := mem_Icc.mp hc
  have hpos : 0 < (x - step x c).val + c := by omega
  have hlt : (x - step x c).val + c < 2 * (2*n+1) := by omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk1 : k = 1 := by nlinarith
  rw [hk1, mul_one] at hk
  exact min_eq_right (by omega)

private theorem step_unique {n : ℕ} {x y : Vert n} {c : ℕ} (h : (y-x).val = c) :
    step x c = y := by
  have hc : c < 2*n+1 := h ▸ (y-x).isLt
  have he : (Nat.cast c : Vert n) = y-x := Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt hc, h])
  unfold step
  rw [he]
  abel

private theorem colour_neighbours {n : ℕ} (x : Vert n) (c : ℕ) :
    (univ.filter fun y => colour x y = c).card ≤ 2 := by
  let T : Finset (Vert n) := {step x c, x - (Nat.cast c : Vert n)}
  have hsub : (univ.filter fun y => colour x y = c) ⊆ T := by
    intro y hy
    have hc := (mem_filter.mp hy).2
    rcases min_choice (x-y).val (y-x).val with h | h
    · have h' : (x-y).val = c := h.symm.trans hc
      have hh := step_unique h'
      have he : y = x - (Nat.cast c : Vert n) := by unfold step at hh; rw [← hh]; abel
      simp [T, he]
    · have h' : (y-x).val = c := h.symm.trans hc
      simp [T, step_unique h']
  exact (card_le_card hsub).trans card_le_two

end Circular

section Counts

variable {n : ℕ}

private def link (V A : Finset (Vert n)) (B : Finset ℕ) :=
  (A ×ˢ B).filter fun z => step z.1 z.2 ∈ V

private def ForwardMix (V : Finset (Vert n)) (p E : ℝ) :=
  ∀ A : Finset (Vert n), ∀ B ⊆ palette n,
    p * A.card * B.card - E ≤ ((link V A B).card : ℝ)

private def ColourMix (C : Finset ℕ) (n : ℕ) (r E : ℝ) :=
  ∀ A Y : Finset (Vert n), (((A ×ˢ Y).filter
    fun z => (z.2 - z.1).val ∈ C).card : ℝ) ≤ r * A.card * Y.card + E

private theorem count_filter_bit {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) :
    (((A ×ˢ B).filter fun z => P z.1 z.2).card : ℝ) =
      ∑ a ∈ A, ∑ b ∈ B, if P a b then 1 else 0 := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_product]
  simp

private theorem link_sum_left (V A : Finset (Vert n)) (B : Finset ℕ) :
    ((link V A B).card : ℝ) =
      ∑ a ∈ A, ((B.filter fun c => step a c ∈ V).card : ℝ) := by
  have hh : ((link V A B).card : ℝ) = ∑ a ∈ A, ∑ b ∈ B, if step a b ∈ V then 1 else 0 := by
    convert count_filter_bit A B (fun a c => step a c ∈ V) using 3 <;> (try ext z) <;> (try simp [link]) <;> split <;> simp_all
  rw [hh]
  refine sum_congr rfl fun a _ => ?_
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  simp

private theorem link_sum_right (V A : Finset (Vert n)) (B : Finset ℕ) :
    ((link V A B).card : ℝ) =
      ∑ c ∈ B, ((A.filter fun a => step a c ∈ V).card : ℝ) := by
  rw [link_sum_left]
  simp_rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  simpa using (sum_comm : (∑ a ∈ A, ∑ b ∈ B, (if step a b ∈ V then 1 else 0 : ℝ)) = _)

private theorem link_lost (V Y A : Finset (Vert n)) (B : Finset ℕ) :
    (link V A B).card ≤ (link (V \ Y) A B).card + (link Y A B).card := by
  apply (card_le_card (_ : link V A B ⊆ link (V \ Y) A B ∪ link Y A B)).trans (card_union_le _ _)
  intro x hx
  simp only [link, mem_filter, mem_product, mem_sdiff, mem_union] at hx ⊢
  tauto

private theorem link_right_bound (Y A : Finset (Vert n)) (B : Finset ℕ) :
    (link Y A B).card ≤ Y.card * B.card := by
  have h := link_sum_right Y A B
  have hh (c : ℕ) : (A.filter fun a => step a c ∈ Y).card ≤ Y.card :=
    card_le_card_of_injOn (step · c) (fun _ hx => (mem_filter.mp hx).2) (step_inj_left c).injOn
  have h' : ((link Y A B).card : ℝ) ≤ (Y.card : ℝ) * B.card := by
    rw [h]
    calc
      _ ≤ ∑ _c ∈ B, (Y.card : ℝ) := sum_le_sum fun c _ => by exact_mod_cast hh c
      _ = _ := by simp [mul_comm]
  exact_mod_cast h'

private theorem link_left_bound (Y A : Finset (Vert n)) (B : Finset ℕ) (hB : B ⊆ palette n) :
    (link Y A B).card ≤ A.card * Y.card := by
  have h := link_sum_left Y A B
  have hh (a : Vert n) : (B.filter fun c => step a c ∈ Y).card ≤ Y.card :=
    card_le_card_of_injOn (step a) (fun _ hx => (mem_filter.mp hx).2)
      ((step_inj_right a).mono ((filter_subset _ _).trans hB))
  have h' : ((link Y A B).card : ℝ) ≤ (A.card : ℝ) * Y.card := by
    rw [h]
    calc
      _ ≤ ∑ _a ∈ A, (Y.card : ℝ) := sum_le_sum fun a _ => by exact_mod_cast hh a
      _ = _ := by simp
  exact_mod_cast h'

private theorem link_colour_bound {C B : Finset ℕ} {Y A : Finset (Vert n)}
    (hB : B ⊆ C) (hC : C ⊆ palette n) {r E : ℝ} (h : ColourMix C n r E) :
    ((link Y A B).card : ℝ) ≤ r * A.card * Y.card + E := by
  refine le_trans ?_ (h A Y)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun z => (z.1, step z.1 z.2)) ?_ ?_
  · intro ⟨a,c⟩ hz
    obtain ⟨hab, hy⟩ := mem_filter.mp hz
    obtain ⟨ha, hc⟩ := mem_product.mp hab
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hy⟩,
      by rw [step_val a (hC (hB hc))]; exact hB hc⟩
  · intro ⟨a,c⟩ hz ⟨a',c'⟩ hz' he
    have e : a = a' := congrArg Prod.fst he
    subst a'
    exact Prod.ext rfl (step_inj_right a (hC (hB (mem_product.mp (mem_filter.mp hz).1).2))
      (hC (hB (mem_product.mp (mem_filter.mp hz').1).2)) (congrArg Prod.snd he))

private theorem energy_discrepancy (M : Vert n → Vert n → ℝ) {E : ℝ}
    (hE : 0 ≤ E) (hL : (Fintype.card (Vert n) : ℝ)^4 * energy M ≤ E^4)
    (A B : Finset (Vert n)) : |∑ a ∈ A, ∑ b ∈ B, M a b| ≤ E := by
  have hnn : 0 ≤ energy M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hA : (A.card : ℝ)^2 ≤ (Fintype.card (Vert n) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_le_univ A)) 2
  have hB : (B.card : ℝ)^2 ≤ (Fintype.card (Vert n) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_le_univ B)) 2
  have h : (∑ a ∈ A, ∑ b ∈ B, M a b)^4 ≤ (Fintype.card (Vert n) : ℝ)^4 * energy M :=
    (discrepancy_four M A B).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul hA hB (by positivity) (by positivity)) hnn).trans_eq (by ring))
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hE (by omega : 4 ≠ 0)).mp
  rw [show |∑ a ∈ A, ∑ b ∈ B, M a b| ^ 4 = (∑ a ∈ A, ∑ b ∈ B, M a b) ^ 4 by
    rw [show (4:ℕ) = 2*2 by omega, pow_mul, pow_mul, sq_abs]]
  exact h.trans hL

private theorem forwardMix_of_discrepancy (V : Finset (Vert n)) (p E : ℝ)
    (H : ∀ A B : Finset (Vert n), |∑ a ∈ A, ∑ b ∈ B, (bit V (a + b) - p)| ≤ E) :
    ForwardMix V p E := by
  intro A B hB
  let f (c : ℕ) := (Nat.cast c : Vert n)
  have hf : Set.InjOn f ↑B := by
    intro c hc d hd he
    exact step_inj_right (0 : Vert n) (hB hc) (hB hd) (by change (0 : Vert n) + f c = 0 + f d; rw [he])
  have h := H A (B.image f)
  have he : (∑ a ∈ A, ∑ b ∈ B.image f, (bit V (a+b)-p)) =
      ((link V A B).card : ℝ) - p * A.card * B.card := by
    conv_lhs =>
      arg 2
      intro a
      rw [sum_image hf]
    rw [link_sum_left]
    simp only [f, step, bit, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hcard (a : Vert n) : (((B.filter fun c => a + (Nat.cast c : Vert n) ∈ V).card : ℝ)) =
        ∑ c ∈ B, if a + (Nat.cast c : Vert n) ∈ V then 1 else 0 := by
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      simp
    simp_rw [hcard]
    ring
  rw [he, abs_le] at h
  linarith [h.1]

private theorem colourMix_of_discrepancy (C : Finset ℕ) (hC : C ⊆ palette n)
    (r E : ℝ) (hr : 0 ≤ r)
    (H : ∀ A B : Finset (Vert n),
      |∑ a ∈ A, ∑ b ∈ B, centered (palette n) C r (b-a).val| ≤ E) :
    ColourMix C n r E := by
  intro A Y
  have hh : (((A ×ˢ Y).filter fun z => (z.2-z.1).val ∈ C).card : ℝ) =
      ∑ a ∈ A, ∑ y ∈ Y, if (y-a).val ∈ C then 1 else 0 := by
    convert count_filter_bit A Y (fun a y => (y-a).val ∈ C) using 3 <;> (try ext z) <;> (try simp) <;> split <;> simp_all
  rw [hh]
  have h := (abs_le.mp (H A Y)).2
  have he : (∑ a ∈ A, ∑ y ∈ Y, bit C (y-a).val) ≤
      (∑ a ∈ A, ∑ y ∈ Y, centered (palette n) C r (y-a).val) +
      r * A.card * Y.card := by
    have heq : r * (A.card : ℝ) * Y.card = ∑ _a ∈ A, ∑ _y ∈ Y, r := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    rw [heq, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : (y-a).val ∈ palette n
    · simp [centered, h]
    · have h' : (y-a).val ∉ C := fun hc => h (hC hc)
      simpa [centered, bit, h, h'] using hr
  have hh' : (∑ a ∈ A, ∑ b ∈ Y, bit C (b-a).val) =
      ∑ a ∈ A, ∑ y ∈ Y, if (y-a).val ∈ C then 1 else 0 := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
    by_cases h : (y-a).val ∈ C <;> simp [bit, h]
  linarith

end Counts

section Reservoirs

variable {n : ℕ}

private theorem moment_intersection {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    {V₀ : Ω → Finset (Vert n)} {C₀ : Ω → Finset ℕ} {μ : ℝ}
    (hC₀ : ∀ ω, C₀ ω ⊆ palette n)
    (law : ∀ A : Finset (Vert n), ∀ B ⊆ palette n,
      ∑ ω with V₀ ω = A ∧ C₀ ω = B, w ω =
        (μ ^ A.card * (1 - μ) ^ ((2*n+1) - A.card)) *
        (μ ^ B.card * (1 - μ) ^ (n - B.card)))
    (x : Vert n) :
    containsMoments w (fun ω => (C₀ ω).filter fun c => step x c ∈ V₀ ω) (palette n) (μ^2) := by
  intro S hS
  have hl := mean_joint_subset_of_law (w := w) (p := μ) (U := univ)
    (fun ω => subset_univ (V₀ ω)) hC₀
    (by
      intro A _ B hB
      simp only [card_univ, Fintype.card_fin, show (palette n).card = n by simp [palette]]
      convert law A B hB using 2
      ext ω
      simp)
    (S.image (step x)) S (subset_univ _) hS
  rw [card_image_of_injOn ((step_inj_right x).mono hS), ← mul_pow, ← pow_two] at hl
  have he (ω : Ω) : (∏ i ∈ S, bit ((C₀ ω).filter fun c => step x c ∈ V₀ ω) i) =
      bit (V₀ ω).powerset (S.image (step x)) * bit (C₀ ω).powerset S := by
    have hh : S ⊆ (C₀ ω).filter (fun c => step x c ∈ V₀ ω) ↔
        S.image (step x) ⊆ V₀ ω ∧ S ⊆ C₀ ω := by
      rw [image_subset_iff]
      constructor
      · intro hh
        exact ⟨fun _ hi => (mem_filter.mp (hh hi)).2, fun _ hi => (mem_filter.mp (hh hi)).1⟩
      · rintro ⟨h₁, h₂⟩ i hi
        exact mem_filter.mpr ⟨h₂ hi, h₁ i hi⟩
    rw [prod_bit]
    simp only [bit, mem_powerset, hh]
    split_ifs <;> simp_all
  simpa only [he] using hl

private theorem high_weight {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (ht : ∑ ω, w ω = 1) (g : Ω → ℝ)
    (hg : ∀ ω, 0 ≤ g ω) (T : ℝ) (hT : 0 < T)
    (hmean : mean w g ≤ T / 4) :
    (3 / 4 : ℝ) ≤ ∑ ω with g ω ≤ T, w ω := by
  have hl : T * (∑ ω with ¬ g ω ≤ T, w ω) ≤ mean w g := by
    rw [mul_sum]
    calc
      _ ≤ ∑ ω with ¬ g ω ≤ T, w ω * g ω :=
        sum_le_sum fun ω hω => by
          have hh := (mem_filter.mp hω).2
          rw [mul_comm T]
          exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hh)) (hw ω)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
        mul_nonneg (hw ω) (hg ω)
  have he := sum_filter_add_sum_filter_not (s := (univ : Finset Ω)) (p := fun ω => g ω ≤ T) w
  rw [ht] at he
  have hb : (∑ ω with ¬ g ω ≤ T, w ω) ≤ 1 / 4 :=
    calc _ ≤ (T/4)/T := (le_div_iff₀' hT).mpr (hl.trans hmean)
      _ = 1/4 := by field_simp
  linarith

private theorem good_reservoirs {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (V V₀ : Ω → Finset (Vert n)) (C C₀ : Ω → Finset ℕ) {p r μ ξ : ℝ}
    (hn : 0 < n) (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hm : 0 ≤ μ) (hm' : μ ≤ 1) (hx : 0 < ξ) (hx' : ξ ≤ 1)
    (hsize : 162000 ≤ ξ^32 * n)
    (hw : ∀ ω, 0 ≤ w ω) (ht : ∑ ω, w ω = 1)
    (hC : ∀ ω, C ω ⊆ palette n) (hC₀ : ∀ ω, C₀ ω ⊆ palette n)
    (lawV : ∀ A : Finset (Vert n), ∑ ω with V ω = A, w ω =
      p ^ A.card * (1 - p) ^ ((2*n+1) - A.card))
    (lawC : ∀ B ⊆ palette n, ∑ ω with C ω = B, w ω =
      r ^ B.card * (1 - r) ^ (n - B.card))
    (law₀ : ∀ A : Finset (Vert n), ∀ B ⊆ palette n, ∑ ω with V₀ ω = A ∧ C₀ ω = B, w ω =
      (μ ^ A.card * (1 - μ) ^ ((2*n+1) - A.card)) *
      (μ ^ B.card * (1 - μ) ^ (n - B.card))) :
    ∃ G : Finset Ω, (3 / 4 : ℝ) ≤ ∑ ω ∈ G, w ω ∧ ∀ ω ∈ G,
      ForwardMix (V ω) p (ξ^8 * (n:ℝ)^2) ∧ ForwardMix (V₀ ω) μ (ξ^8 * (n:ℝ)^2) ∧
      ColourMix (C ω) n r (ξ^8 * (n:ℝ)^2) ∧ r*n - ξ*n ≤ (C ω).card ∧
      ∀ x : Vert n, μ^2*n - ξ*n ≤ (((C₀ ω).filter fun c => step x c ∈ V₀ ω).card : ℝ) := by
  let U : Finset (Vert n) := univ
  let I := palette n
  let N := (n : ℝ)
  let W := (2*n+1 : ℕ)
  let M (ω : Ω) (a b : Vert n) := centered U (V ω) p (a+b)
  let M₀ (ω : Ω) (a b : Vert n) := centered U (V₀ ω) μ (a+b)
  let P (ω : Ω) (a b : Vert n) := centered I (C ω) r (b-a).val
  let Q (x : Vert n) (ω : Ω) := (C₀ ω).filter fun c => step x c ∈ V₀ ω
  let g (ω : Ω) := energy (M ω) + energy (M₀ ω) + energy (P ω) +
    (((C ω).card : ℝ) - r*N)^4 + ∑ x, (((Q x ω).card : ℝ) - μ^2*N)^4
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hW : (W : ℝ) ≤ 3 * N := by dsimp [W]; push_cast; dsimp [N] at *; linarith
  have hI : (palette n).card = n := by simp [palette]
  have hU : U.card = W := by simp [U, W]
  have hv : containsMoments w V U p := moment_of_law (fun _ => subset_univ _)
    (by
      intro A _
      rw [hU]
      convert lawV A using 2
      ext ω
      simp)
  have hv₀ : containsMoments w V₀ U μ := by
    intro S hS
    have hl := mean_joint_subset_of_law (w := w) (p := μ) (U := U)
      (fun ω => subset_univ (V₀ ω)) hC₀ (by
        intro A _ B hB
        rw [hU, hI]
        convert law₀ A B hB using 2
        ext ω
        simp)
      S (∅ : Finset ℕ) hS (empty_subset _)
    simp only [prod_bit]
    simpa [bit, show ∀ S : Finset ℕ, ∅ ∈ S.powerset from fun _ => mem_powerset.mpr (empty_subset _)] using hl
  have hc : containsMoments w C I r := moment_of_law hC
    (by
      intro A hA
      change _ = r ^ A.card * (1-r)^((palette n).card-A.card)
      rw [hI]
      convert lawC A hA using 2
      ext ω
      simp)
  have hq (x : Vert n) : containsMoments w (Q x) I (μ^2) := moment_intersection hC₀ law₀ x
  have hM : mean w (fun ω => energy (M ω)) ≤ 3 * (W : ℝ)^3 := by
    have hh := mean_energy hw ht hp hp' hv (fun a b : Vert n => a+b)
      (fun a _ _ => add_left_cancel) (fun b _ _ => add_right_cancel)
    simpa [M, W, Fintype.card_fin] using hh.trans_eq (by simp [Fintype.card_fin, W]; ring)
  have hM₀ : mean w (fun ω => energy (M₀ ω)) ≤ 3 * (W : ℝ)^3 := by
    have hh := mean_energy hw ht hm hm' hv₀ (fun a b : Vert n => a+b)
      (fun a _ _ => add_left_cancel) (fun b _ _ => add_right_cancel)
    exact hh.trans_eq (by simp [Fintype.card_fin, W]; ring)
  have hP : mean w (fun ω => energy (P ω)) ≤ 3 * (W : ℝ)^3 := by
    have hh := mean_energy hw ht hr hr' hc (fun a b : Vert n => (b-a).val)
      (fun a b b' h => (sub_left_inj (a := a)).mp (Fin.ext h))
      (fun b a a' h => (sub_right_inj (a := b)).mp (Fin.ext h))
    exact hh.trans_eq (by simp [Fintype.card_fin, W]; ring)
  have hC4 : mean w (fun ω => (((C ω).card : ℝ) - r*N)^4) ≤ 3 * N^2 := by
    simpa only [hI] using mean_card_four hC hw ht hr hr' hc
  have hQ4 (x : Vert n) : mean w (fun ω => (((Q x ω).card : ℝ) - μ^2*N)^4) ≤ 3 * N^2 := by
    have hh := mean_card_four (fun ω => (filter_subset _ _).trans (hC₀ ω)) hw ht
      (sq_nonneg μ) (pow_le_one₀ hm hm') (hq x)
    simpa only [hI] using hh
  have hN3 : 0 ≤ N^3 := by positivity
  have hmean : mean w g ≤ 2000 * N^3 / 4 := by
    have hsum : (∑ x : Vert n, mean w (fun ω => (((Q x ω).card : ℝ) - μ^2*N)^4)) ≤
        (W : ℝ) * (3 * N^2) := by
      simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using
        sum_le_sum (s := (univ : Finset (Vert n))) fun x _ => hQ4 x
    have hW3 := pow_le_pow_left₀ (show 0 ≤ (W : ℝ) by positivity) hW 3
    have hWN := mul_le_mul_of_nonneg_right hW (show 0 ≤ 3*N^2 by positivity)
    have hN2 := mul_le_mul_of_nonneg_right hN (sq_nonneg N)
    rw [← mean_sum (f := fun x ω => (((Q x ω).card : ℝ) - μ^2*N)^4) (A := univ)] at hsum
    simp only [g, mean, mul_add, sum_add_distrib] at hsum hM hM₀ hP hC4 ⊢
    linarith only [hM, hM₀, hP, hC4, hsum, hW3, hWN, hN2, hN3]
  have hneng (A : Vert n → Vert n → ℝ) : 0 ≤ energy A :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let G := univ.filter fun ω => g ω ≤ 2000 * N^3
  refine ⟨G, high_weight hw ht g (fun ω => by
    dsimp [g]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hneng _) (hneng _)) (hneng _))
      (by positivity)) (sum_nonneg fun _ _ => by positivity)) _
    (by positivity) hmean, ?_⟩
  intro ω hω
  have hg := (mem_filter.mp hω).2
  have hsum (A : Vert n → ℝ) (ha : ∀ a, 0 ≤ A a) (a : Vert n) :
      A a ≤ ∑ x, A x := single_le_sum (fun b _ => ha b) (mem_univ a)
  have hloc : ∀ x, (((Q x ω).card : ℝ) - μ^2*N)^4 ≤ 2000 * N^3 := by
    intro x
    have hx := hsum (fun x => (((Q x ω).card : ℝ) - μ^2*N)^4) (fun _ => by positivity) x
    dsimp [g] at hg
    linarith only [hg, hx, hneng (M ω), hneng (M₀ ω), hneng (P ω),
      show 0 ≤ (((C ω).card : ℝ) - r*N)^4 by positivity]
  have hC' : (((C ω).card : ℝ) - r*N)^4 ≤ 2000 * N^3 := by
    dsimp [g] at hg
    linarith only [hg, hneng (M ω), hneng (M₀ ω), hneng (P ω),
      show 0 ≤ ∑ x, (((Q x ω).card : ℝ) - μ^2*N)^4 from sum_nonneg fun _ _ => by positivity]
  have hpow : 2000 * N^3 ≤ (ξ*N)^4 := by
    have hξ4 := pow_le_pow_of_le_one hx.le hx' (by norm_num : 4 ≤ (32:ℕ))
    have hh := hsize.trans (mul_le_mul_of_nonneg_right hξ4 (show 0 ≤ N by positivity))
    have hm := mul_le_mul_of_nonneg_right hh hN3
    linarith
  have hlow (a b : ℝ) (h : (a-b)^4 ≤ 2000 * N^3) : b - ξ*N ≤ a := by
    have h' := (pow_le_pow_iff_left₀ (abs_nonneg (a-b)) (by positivity : 0 ≤ ξ*N)
      (by omega : 4 ≠ 0)).mp (by
        rw [show |a-b|^4 = (a-b)^4 by
          rw [show (4:ℕ) = 2*2 by omega, pow_mul, pow_mul, sq_abs]]
        exact h.trans hpow)
    linarith [(abs_le.mp h').1]
  have henergy (F : Vert n → Vert n → ℝ) (hf : energy F ≤ 2000 * N^3) :
      (Fintype.card (Vert n) : ℝ)^4 * energy F ≤ (ξ^8 * N^2)^4 := by
    have hW4 := pow_le_pow_left₀ (show 0 ≤ (W:ℝ) by positivity) hW 4
    have hc := mul_le_mul hW4 hf (hneng F) (show 0 ≤ (3*N)^4 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hsize (show 0 ≤ N^7 by positivity)
    rw [Fintype.card_fin]
    change (W:ℝ)^4 * energy F ≤ _
    exact hc.trans (by nlinarith only [hmul])
  have hg' := hg
  dsimp only [g] at hg'
  have hnonC : 0 ≤ (((C ω).card : ℝ)-r*N)^4 := by positivity
  have hnonQ : 0 ≤ ∑ x, (((Q x ω).card : ℝ)-μ^2*N)^4 :=
    sum_nonneg fun _ _ => by positivity
  refine ⟨forwardMix_of_discrepancy _ _ _ ?_, forwardMix_of_discrepancy _ _ _ ?_,
    colourMix_of_discrepancy _ (hC ω) _ _ hr ?_, hlow _ _ hC', fun x => hlow _ _ (hloc x)⟩
  · intro A B
    simpa [M, centered, U] using energy_discrepancy (M ω) (by positivity)
      (henergy _ (by linarith only [hg', hneng (M₀ ω), hneng (P ω), hnonC, hnonQ])) A B
  · intro A B
    simpa [M₀, centered, U] using energy_discrepancy (M₀ ω) (by positivity)
      (henergy _ (by linarith only [hg', hneng (M ω), hneng (P ω), hnonC, hnonQ])) A B
  · exact energy_discrepancy (P ω) (by positivity)
      (henergy _ (by linarith only [hg', hneng (M ω), hneng (M₀ ω), hnonC, hnonQ]))

end Reservoirs

section Finish

variable {n : ℕ}

private abbrev EEdge (n : ℕ) := Edge (Vert n) (Vert n) ℕ

private def coloured (X Y : Finset (Vert n)) (D : Finset ℕ) (e : EEdge n) : Prop :=
  e.1 ∈ X ∧ e.2.1 ∈ Y ∧ e.2.2 ∈ D ∧ colour e.1 e.2.1 = e.2.2

private theorem matching_subsets {X Y : Finset (Vert n)} {D : Finset ℕ}
    {M : Finset (EEdge n)} (hM : Valid (coloured X Y D) M) :
    lefts M ⊆ X ∧ rights M ⊆ Y ∧ labels M ⊆ D := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact (hM.allowed e he).1
  · intro _ h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact (hM.allowed e he).2.1
  · intro _ h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact (hM.allowed e he).2.2.1

private theorem bounded_fibers {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → β) (hf : ∀ a ∈ A, f a ∈ B) (k : ℕ)
    (h : ∀ b ∈ B, (A.filter fun a => f a = b).card ≤ k) :
    A.card ≤ B.card * k := by
  rw [card_eq_sum_card_fiberwise hf]
  exact (sum_le_sum h).trans_eq (by simp)

private theorem rep_bound_left (X Z : Finset (Vert n)) (c : ℕ) :
    ((X ×ˢ Z).filter fun z => colour z.1 z.2 = c).card ≤ 2 *
      (X.filter fun x => ∃ y ∈ Z, colour x y = c).card := by
  rw [mul_comm]
  apply bounded_fibers _ _ Prod.fst
  · intro z hz
    obtain ⟨h, hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp h).1, z.2, (mem_product.mp h).2, hc⟩
  · intro x _
    apply le_trans _ (colour_neighbours x c)
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro z hz
      have hh := mem_filter.mp hz
      have h := (mem_filter.mp hh.1).2
      exact mem_filter.mpr ⟨mem_univ _, hh.2 ▸ h⟩
    · intro a ha b hb he
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

private theorem rep_loss (X Z Y : Finset (Vert n)) (c : ℕ) :
    ((X ×ˢ Z).filter fun z => colour z.1 z.2 = c).card ≤
    ((X ×ˢ (Z \ Y)).filter fun z => colour z.1 z.2 = c).card + 2 * Y.card := by
  have hh : ((X ×ˢ Y).filter fun z => colour z.1 z.2 = c).card ≤ 2 * Y.card := by
    have hs : ((X ×ˢ Y).filter fun z => colour z.1 z.2 = c).card =
        ((Y ×ˢ X).filter fun z => colour z.1 z.2 = c).card := by
      refine card_bij (fun z _ => z.swap) ?_ ?_ ?_
      · intro z hz
        simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hz ⊢
        exact ⟨⟨hz.1.2, hz.1.1⟩, (min_comm _ _).trans hz.2⟩
      · intro a _ b _ he
        exact Prod.swap_injective he
      · intro z hz
        refine ⟨z.swap, ?_, by simp⟩
        simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hz ⊢
        exact ⟨⟨hz.1.2, hz.1.1⟩, (min_comm _ _).trans hz.2⟩
    rw [hs]
    exact (rep_bound_left Y X c).trans (Nat.mul_le_mul_left 2 (card_filter_le _ _))
  have h : ((X ×ˢ Z).filter fun z => colour z.1 z.2 = c) ⊆
      ((X ×ˢ (Z \ Y)).filter fun z => colour z.1 z.2 = c) ∪
      ((X ×ˢ Y).filter fun z => colour z.1 z.2 = c) := by
    intro z hz
    simp only [mem_filter, mem_product, mem_sdiff, mem_union] at hz ⊢
    tauto
  exact ((card_le_card h).trans (card_union_le _ _)).trans (Nat.add_le_add_left hh _)

private theorem local_reserve_loss (V Y : Finset (Vert n)) (C : Finset ℕ) (hC : C ⊆ palette n)
    (x : Vert n) :
    (C.filter fun c => step x c ∈ V).card ≤
      (C.filter fun c => step x c ∈ V \ Y).card + Y.card := by
  have h : (C.filter fun c => step x c ∈ Y).card ≤ Y.card :=
    card_le_card_of_injOn _ (fun _ hc => (mem_filter.mp hc).2)
      ((step_inj_right x).mono ((filter_subset _ _).trans hC))
  have hs : (C.filter fun c => step x c ∈ V) ⊆
      (C.filter fun c => step x c ∈ V \ Y) ∪ (C.filter fun c => step x c ∈ Y) := by
    intro c hc
    simp only [mem_filter, mem_sdiff, mem_union] at hc ⊢
    tauto
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add_left h _)

private theorem bridge_two {V A Y : Finset (Vert n)} {B : Finset ℕ}
    (hB : B ⊆ palette n) (f : Vert n → Vert n) (g : Vert n → ℕ)
    (hc : Y.card * B.card + 2*A.card < (link V A B).card) :
    ∃ a ∈ A, ∃ b ∈ B, step a b ∈ V \ Y ∧ step a b ≠ f a ∧ b ≠ g a := by
  let L := link (V \ Y) A B
  by_contra! h
  have h' : L.card ≤ 2 * A.card := by
    rw [mul_comm]
    apply bounded_fibers L A Prod.fst (fun a ha => (mem_product.mp (mem_filter.mp ha).1).1)
    intro a ha
    have hs : ((L.filter fun z => z.1 = a).image Prod.snd) ⊆
        ({g a} ∪ B.filter fun b => step a b = f a) := by
      intro b hb
      obtain ⟨⟨a', b'⟩, hz, rfl⟩ := mem_image.mp hb
      have hza := (mem_filter.mp hz).2
      change a' = a at hza
      subst a'
      have hL := mem_filter.mp (mem_filter.mp hz).1
      have hbB := (mem_product.mp hL.1).2
      have hh := h a ha b' hbB hL.2
      simp only [mem_union, mem_singleton, mem_filter]
      by_cases hg : b' = g a
      · exact Or.inl hg
      · exact Or.inr ⟨hbB, by by_contra hf; exact hg (hh hf)⟩
    have hI : Set.InjOn (Prod.snd : Vert n × ℕ → ℕ) ↑(L.filter fun z => z.1 = a) :=
      fun x hx y hy he => Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    rw [← card_image_of_injOn hI]
    have hcard : (B.filter fun b => step a b = f a).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      exact step_inj_right a (hB (mem_filter.mp hx).1) (hB (mem_filter.mp hy).1)
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (by simpa using Nat.add_le_add_left hcard 1))
  have hl := link_lost V Y A B
  have hy := link_right_bound Y A B
  change _ ≤ L.card + _ at hl
  omega

private theorem finish_one {X Z V V₀ Y : Finset (Vert n)} {C₀ D : Finset ℕ}
    {M : Finset (EEdge n)} {s : ℕ} {a₀ b₀ p E d : ℝ}
    (hM : Valid (coloured X (V ∪ V₀ ∪ Z) D) M)
    (hY : rights M ⊆ V ∪ Y) (hYc : (Y.card : ℝ) ≤ 3*d)
    (hVZ : Disjoint V Z) (hV₀Z : Disjoint V₀ Z) (hV₀V : Disjoint V₀ V)
    (hX : X.card = s) (hD : D.card = s) (hsmall : M.card < s)
    (hDI : D ⊆ palette n) (hC₀D : C₀ ⊆ D)
    (hrep : ∀ c ∈ D, 2*b₀+6*d ≤ (((X ×ˢ Z).filter fun z => colour z.1 z.2 = c).card : ℝ))
    (hloc : ∀ x : Vert n, a₀+3*d ≤ (((C₀.filter fun c => step x c ∈ V₀).card : ℝ)))
    (hmix : ForwardMix V₀ p E)
    (hbridge : ∀ a b : ℝ, a₀ ≤ a → b₀ ≤ b → 3*d*b+2*a < p*a*b-E) :
    ∃ M' Y', Valid (coloured X (V ∪ V₀ ∪ Z) D) M' ∧ M'.card = M.card+1 ∧
      rights M' ⊆ V ∪ Y' ∧ Y'.card ≤ Y.card+3 := by
  obtain ⟨hMX, _, hMD⟩ := matching_subsets hM
  have hleft : (X \ lefts M).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hMX, hX, hM.card_lefts]
    omega
  have hright : (D \ labels M).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hMD, hD, hM.card_labels]
    omega
  obtain ⟨x, hx⟩ := hleft
  obtain ⟨c, hc⟩ := hright
  obtain ⟨hxX, hxM⟩ := mem_sdiff.mp hx
  obtain ⟨hcD, hcM⟩ := mem_sdiff.mp hc
  have fresh₀ {v : Vert n} (hv : v ∈ V₀ \ Y) : v ∉ rights M :=
    fun h => (mem_sdiff.mp hv).2 ((mem_union.mp (hY h)).resolve_left
      (Finset.disjoint_left.mp hV₀V (mem_sdiff.mp hv).1))
  have freshZ {v : Vert n} (hv : v ∈ Z \ Y) : v ∉ rights M :=
    fun h => (mem_sdiff.mp hv).2 ((mem_union.mp (hY h)).resolve_left
      (Finset.disjoint_left.mp hVZ.symm (mem_sdiff.mp hv).1))
  have extend (x : Vert n) (y : Vert n) (c : ℕ) (hx : x ∉ lefts M) (hy : y ∉ rights M)
      (hc : c ∉ labels M) (he : coloured X (V ∪ V₀ ∪ Z) D (x,y,c)) :
      ∃ M' Y', Valid (coloured X (V ∪ V₀ ∪ Z) D) M' ∧ M'.card = M.card+1 ∧
        rights M' ⊆ V ∪ Y' ∧ Y'.card ≤ Y.card+3 := by
    obtain ⟨M', hh, hcard, _, _, hr⟩ := add_one hM x y c hx hy hc he
    refine ⟨M', insert y Y, hh, hcard, hr.trans ?_, (card_insert_le _ _).trans (by omega)⟩
    intro z hz
    have hp := mem_insert.mp hz
    rcases hp with rfl | hz
    · exact mem_union_right _ (mem_insert_self _ _)
    · rcases mem_union.mp (hY hz) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_insert_of_mem h)
  let L := C₀.filter fun a => step x a ∈ V₀ \ Y
  let K := X.filter fun u => ∃ z ∈ Z \ Y, colour u z = c
  have hLC : L ⊆ C₀ := filter_subset _ _
  have hL : a₀ ≤ (L.card : ℝ) := by
    have h := local_reserve_loss V₀ Y C₀ (hC₀D.trans hDI) x
    have h' : (((C₀.filter fun c => step x c ∈ V₀).card : ℝ)) ≤ L.card + Y.card := by exact_mod_cast h
    linarith [hloc x]
  have hK : b₀ ≤ (K.card : ℝ) := by
    have h := (rep_loss X Z Y c).trans (Nat.add_le_add_right (rep_bound_left X (Z \ Y) c) _)
    have h' : (((X ×ˢ Z).filter fun z => colour z.1 z.2 = c).card : ℝ) ≤
        2*(K.card : ℝ)+2*Y.card := by exact_mod_cast h
    linarith [hrep c hcD]
  by_cases hLm : L ⊆ labels M
  swap
  · obtain ⟨a, ha, haM⟩ := not_subset.mp hLm
    have hy := (mem_filter.mp ha).2
    exact extend x (step x a) a hxM (fresh₀ hy) haM
      ⟨hxX, mem_union_left _ (mem_union_right _ (mem_sdiff.mp hy).1), hC₀D (hLC ha),
        colour_step x (hDI (hC₀D (hLC ha)))⟩
  by_cases hKm : K ⊆ lefts M
  swap
  · obtain ⟨u, hu, huM⟩ := not_subset.mp hKm
    obtain ⟨huX, z, hz, hzc⟩ := mem_filter.mp hu
    exact extend u z c huM (freshZ hz) hcM
      ⟨huX, mem_union_right _ (mem_sdiff.mp hz).1, hcD, hzc⟩
  let P := M.filter fun e => e.2.2 ∈ L
  let Q := M.filter fun e => e.1 ∈ K
  let A := lefts P
  let B := labels Q
  have hP : Valid (coloured X (V ∪ V₀ ∪ Z) D) P := hM.mono (filter_subset _ _)
  have hQ : Valid (coloured X (V ∪ V₀ ∪ Z) D) Q := hM.mono (filter_subset _ _)
  have hPL : labels P = L := by
    ext a
    constructor
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp he).2
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hLm ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨he,ha⟩)
  have hQK : lefts Q = K := by
    ext a
    constructor
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp he).2
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hKm ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨he,ha⟩)
  have hA : a₀ ≤ (A.card : ℝ) := by
    have hh := hP.card_labels
    rw [hPL] at hh
    simpa [A, hP.card_lefts, ← hh] using hL
  have hB : b₀ ≤ (B.card : ℝ) := by
    have hh := hQ.card_lefts
    rw [hQK] at hh
    simpa [B, hQ.card_labels, ← hh] using hK
  have hBI : B ⊆ palette n := (image_subset_image (filter_subset _ _)).trans (hMD.trans hDI)
  have hpick (u : Vert n) (hu : u ∈ A) : ∃ e ∈ P, e.1 = u := mem_image.mp hu
  let e (u : Vert n) : EEdge n := if h : u ∈ A then (hpick u h).choose else (u,u,0)
  have he (u : Vert n) (hu : u ∈ A) : e u ∈ P ∧ (e u).1 = u := by
    simpa [e, hu] using (hpick u hu).choose_spec
  have hh : Y.card * B.card + 2*A.card < (link V₀ A B).card := by
    have hh : ((Y.card * B.card + 2*A.card : ℕ) : ℝ) < ((link V₀ A B).card : ℝ) := by
      push_cast
      calc _ ≤ 3*d * B.card + 2 * A.card := by gcongr
        _ < _ := (hbridge _ _ hA hB).trans_le (hmix A B hBI)
    exact_mod_cast hh
  obtain ⟨u, hu, b, hb, hub, hneq, hdiff⟩ :=
    bridge_two hBI (fun u => step x (e u).2.2) (fun u => (e u).2.2) hh
  obtain ⟨v, hv, hvb⟩ := mem_image.mp hb
  have hue := he u hu
  obtain ⟨haM, haL⟩ := mem_filter.mp hue.1
  obtain ⟨hbM, hbK⟩ := mem_filter.mp hv
  obtain ⟨_, z, hz, hzc⟩ := mem_filter.mp hbK
  have hy₁ := (mem_filter.mp haL).2
  have hL1 := hC₀D (hLC haL)
  have hbd : b ∈ D := hvb ▸ (hM.allowed _ hbM).2.2.1
  have hy₁z : step x (e u).2.2 ≠ z := fun h =>
    Finset.disjoint_left.mp hV₀Z (h ▸ (mem_sdiff.mp hy₁).1) (mem_sdiff.mp hz).1
  have hy₂z : step u b ≠ z := fun h =>
    Finset.disjoint_left.mp hV₀Z (h ▸ (mem_sdiff.mp hub).1) (mem_sdiff.mp hz).1
  have hab : e u ≠ v := fun h => hdiff (by rw [h, hvb])
  have hr₁ : coloured X (V ∪ V₀ ∪ Z) D (x, step x (e u).2.2, (e u).2.2) :=
    ⟨hxX, mem_union_left _ (mem_union_right _ (mem_sdiff.mp hy₁).1), hL1,
      colour_step x (hDI hL1)⟩
  have hr₂ : coloured X (V ∪ V₀ ∪ Z) D ((e u).1, step u b, v.2.2) := by
    rw [hue.2, hvb]
    exact ⟨hue.2 ▸ (hM.allowed _ haM).1, mem_union_left _ (mem_union_right _ (mem_sdiff.mp hub).1),
      hbd, colour_step u (hDI hbd)⟩
  have hr₃ : coloured X (V ∪ V₀ ∪ Z) D (v.1, z, c) :=
    ⟨(hM.allowed _ hbM).1, mem_union_right _ (mem_sdiff.mp hz).1, hcD, hzc⟩
  obtain ⟨M', hm', hcard, _, _, hr⟩ := rotate hM haM hbM hab x c
    (step x (e u).2.2) (step u b) z hxM hcM (fresh₀ hy₁) (fresh₀ hub) (freshZ hz)
    (Ne.symm hneq) hy₁z hy₂z hr₁ hr₂ hr₃
  let Y' := insert (step x (e u).2.2) (insert (step u b) (insert z Y))
  refine ⟨M', Y', hm', hcard, hr.trans ?_, ?_⟩
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · apply mem_union_right
      simp only [mem_insert, mem_singleton] at ha
      simp only [Y', mem_insert]
      tauto
    · rcases mem_union.mp (hY ha) with hh | hh
      · exact mem_union_left _ hh
      · exact mem_union_right _ (by simp [Y', hh])
  · have h₁ := card_insert_le (step x (e u).2.2) (insert (step u b) (insert z Y))
    have h₂ := card_insert_le (step u b) (insert z Y)
    have h₃ := card_insert_le z Y
    dsimp [Y']
    omega

end Finish

section Repair

variable {n : ℕ}

private theorem pick_link {V A : Finset (Vert n)} {B : Finset ℕ}
    (P Q : Vert n → ℕ → Prop) [DecidableRel P] [DecidableRel Q]
    (hP : ∀ a ∈ A, (B.filter (P a)).card ≤ 2)
    (hQ : ∀ b ∈ B, (A.filter fun a => Q a b).card ≤ 2)
    (hcard : 2*A.card+2*B.card < (link V A B).card) :
    ∃ a ∈ A, ∃ b ∈ B, step a b ∈ V ∧ ¬ P a b ∧ ¬ Q a b := by
  let L := (A ×ˢ B).filter fun z => P z.1 z.2
  let U := (A ×ˢ B).filter fun z => Q z.1 z.2
  have hL : L.card ≤ 2*A.card := by
    rw [mul_comm]
    apply bounded_fibers L A Prod.fst (fun a ha => (mem_product.mp (mem_filter.mp ha).1).1)
    intro a ha
    apply (card_le_card_of_injOn Prod.snd
      (t := B.filter (P a)) ?_ ?_).trans (hP a ha)
    · intro z hz
      have hh := mem_filter.mp hz
      have hz := mem_filter.mp hh.1
      exact mem_filter.mpr ⟨(mem_product.mp hz.1).2, hh.2 ▸ hz.2⟩
    · intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  have hU : U.card ≤ 2*B.card := by
    rw [mul_comm]
    apply bounded_fibers U B Prod.snd (fun b hb => (mem_product.mp (mem_filter.mp hb).1).2)
    intro b hb
    apply (card_le_card_of_injOn Prod.fst
      (t := A.filter fun a => Q a b) ?_ ?_).trans (hQ b hb)
    · intro z hz
      have hh := mem_filter.mp hz
      have hz := mem_filter.mp hh.1
      exact mem_filter.mpr ⟨(mem_product.mp hz.1).1, hh.2 ▸ hz.2⟩
    · intro x hx y hy he
      exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  by_contra! h
  have hsub : link V A B ⊆ L ∪ U := by
    intro ⟨a,b⟩ hab
    obtain ⟨hab, hy⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    by_cases h' : P a b
    · exact mem_union_left _ (mem_filter.mpr ⟨hab, h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hab, h a ha b hb hy h'⟩)
  have := (card_le_card hsub).trans (card_union_le L U)
  omega

private theorem filter_two {α : Type*} (A : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : (A.filter P).card ≤ 1) (hQ : (A.filter Q).card ≤ 1) :
    (A.filter fun x => P x ∨ Q x).card ≤ 2 := by
  have h := (card_le_card (show (A.filter fun x => P x ∨ Q x) ⊆ A.filter P ∪ A.filter Q by
    intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    tauto)).trans (card_union_le _ _)
  omega

private theorem filter_one {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (y : β)
    (hf : Set.InjOn f ↑A) : (A.filter fun a => f a = y).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  exact hf (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

set_option maxHeartbeats 1500000 in
private theorem repair_one {X V Y : Finset (Vert n)} {D C : Finset ℕ}
    {M : Finset (EEdge n)} {l : ℝ} (hM : Valid (coloured X V D) M)
    (hY : rights M ⊆ Y) (hCD : C ⊆ D) (hDI : D ⊆ palette n)
    (x : Vert n) (c : ℕ) (hx : x ∈ X) (hc : c ∈ C)
    (hxM : x ∉ lefts M) (hcM : c ∉ labels M)
    (hxdeg : l ≤ (((C.filter fun b => step x b ∈ V \ Y).card : ℝ)))
    (hcdeg : l + ((D \ C).card : ℝ) ≤ (((X.filter fun a => step a c ∈ V \ Y).card : ℝ)))
    (hcut : ∀ A ⊆ X, ∀ B ⊆ C, l ≤ (A.card : ℝ) → l ≤ (B.card : ℝ) →
      2*A.card + 2*B.card < (link (V \ Y) A B).card) :
    ∃ M' u b T, Valid (coloured X V D) M' ∧ M'.card = M.card+1 ∧
      lefts M' ⊆ insert u (lefts M) ∧ labels M' ⊆ insert b (labels M) ∧
      rights M' ⊆ Y ∪ T ∧ T.card ≤ 3 := by
  let LC := C.filter fun b => step x b ∈ V \ Y
  let LX := X.filter fun a => step a c ∈ V \ Y
  have extend (x : Vert n) (y : Vert n) (c : ℕ) (hx : x ∉ lefts M) (hy : y ∉ rights M)
      (hc : c ∉ labels M) (he : coloured X V D (x,y,c)) :
      ∃ M' u b T, Valid (coloured X V D) M' ∧ M'.card = M.card+1 ∧
        lefts M' ⊆ insert u (lefts M) ∧ labels M' ⊆ insert b (labels M) ∧
        rights M' ⊆ Y ∪ T ∧ T.card ≤ 3 := by
    obtain ⟨M', hh, hcard, hxs, hcs, hr⟩ := add_one hM x y c hx hy hc he
    exact ⟨M', x, c, {y}, hh, hcard, hxs, hcs,
      hr.trans (insert_subset (mem_union_right _ (mem_singleton_self _)) (hY.trans subset_union_left)),
      by simp⟩
  by_cases hLC : LC ⊆ labels M
  swap
  · obtain ⟨b, hb, hbM⟩ := not_subset.mp hLC
    have hh := mem_filter.mp hb
    exact extend x (step x b) b hxM (fun hv => (mem_sdiff.mp hh.2).2 (hY hv)) hbM
      ⟨hx, (mem_sdiff.mp hh.2).1, hCD hh.1, colour_step x (hDI (hCD hh.1))⟩
  by_cases hLX : LX ⊆ lefts M
  swap
  · obtain ⟨a, ha, haM⟩ := not_subset.mp hLX
    have hh := mem_filter.mp ha
    exact extend a (step a c) c haM (fun hv => (mem_sdiff.mp hh.2).2 (hY hv)) hcM
      ⟨hh.1, (mem_sdiff.mp hh.2).1, hCD hc, colour_step a (hDI (hCD hc))⟩
  let P := M.filter fun e => e.2.2 ∈ LC
  let Q := M.filter fun e => e.1 ∈ LX ∧ e.2.2 ∈ C
  have hP : Valid (coloured X V D) P := hM.mono (filter_subset _ _)
  have hQ : Valid (coloured X V D) Q := hM.mono (filter_subset _ _)
  let A := lefts P
  let B := labels Q
  have hPA : A ⊆ X := (matching_subsets hP).1
  have hPB : B ⊆ C := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp he).2.2
  have hPLC : labels P = LC := by
    ext b
    constructor
    · intro hb
      obtain ⟨e, he, rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp he).2
    · intro hb
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hLC hb)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨he,hb⟩)
  have hA : l ≤ (A.card : ℝ) := by
    have hh := hP.card_labels
    rw [hPLC] at hh
    simpa only [A, hP.card_lefts, ← hh, LC] using hxdeg
  -- The colours outside the reservoir can be discarded from the far end of this path.
  have hB : l ≤ (B.card : ℝ) := by
    let J := M.filter fun e => e.1 ∈ LX
    have hJ := hM.mono (show J ⊆ M from filter_subset _ _)
    have hJLX : lefts J = LX := by
      ext a
      constructor
      · intro ha
        obtain ⟨e, he, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp he).2
      · intro ha
        obtain ⟨e, he, rfl⟩ := mem_image.mp (hLX ha)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨he,ha⟩)
    have hsub : labels J ⊆ B ∪ (D \ C) := by
      intro b hb
      obtain ⟨e, he, rfl⟩ := mem_image.mp hb
      have hh := mem_filter.mp he
      by_cases hc : e.2.2 ∈ C
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hh.1, hh.2, hc⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(hM.allowed _ hh.1).2.2.1, hc⟩)
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [hJ.card_labels, ← hJ.card_lefts, hJLX] at hh
    have hh' : (LX.card : ℝ) ≤ B.card + (D \ C).card := by exact_mod_cast hh
    linarith
  have hp (a : Vert n) (ha : a ∈ A) : ∃ e ∈ P, e.1 = a := mem_image.mp ha
  have hq (b : ℕ) (hb : b ∈ B) : ∃ e ∈ Q, e.2.2 = b := mem_image.mp hb
  let e (a : Vert n) : EEdge n := if ha : a ∈ A then (hp a ha).choose else (a,a,0)
  let f (b : ℕ) : EEdge n := if hb : b ∈ B then (hq b hb).choose else (0,0,b)
  have he (a : Vert n) (ha : a ∈ A) : e a ∈ P ∧ (e a).1 = a := by
    simpa [e, ha] using (hp a ha).choose_spec
  have hf (b : ℕ) (hb : b ∈ B) : f b ∈ Q ∧ (f b).2.2 = b := by
    simpa [f, hb] using (hq b hb).choose_spec
  let y (a : Vert n) := step x (e a).2.2
  let z (b : ℕ) := step (f b).1 c
  have hya : Set.InjOn y ↑A := by
    intro a ha a' ha' hh
    have h₁ := (mem_filter.mp (he a ha).1).2
    have h₂ := (mem_filter.mp (he a' ha').1).2
    have hd₁ := hDI (hCD ((mem_filter.mp h₁).1))
    have hd₂ := hDI (hCD ((mem_filter.mp h₂).1))
    have hcc := step_inj_right x hd₁ hd₂ hh
    have heq := hP.labelInj (he a ha).1 (he a' ha').1 hcc
    exact (he a ha).2.symm.trans ((congrArg Prod.fst heq).trans (he a' ha').2)
  obtain ⟨a, ha, b, hb, hmid, hnP, hnQ⟩ :=
    pick_link (V := V \ Y) (A := A) (B := B)
      (fun a b => step a b = y a ∨ b = (e a).2.2)
      (fun a b => step a b = z b ∨ y a = z b)
      (fun a _ => filter_two B _ _ (filter_one B (step a) (y a)
        ((step_inj_right a).mono (hPB.trans (hCD.trans hDI)))) (filter_one B (fun b => b) (e a).2.2 (fun _ _ _ _ h => h)))
      (fun b _ => filter_two A _ _ (filter_one A (step · b) (z b) (step_inj_left b).injOn)
        (filter_one A y (z b) hya))
      (hcut A hPA B hPB hA hB)
  have he' := he a ha
  have hf' := hf b hb
  obtain ⟨heM, heLC⟩ := mem_filter.mp he'.1
  obtain ⟨hfM, hfLX, hfC⟩ := mem_filter.mp hf'.1
  have hya' := (mem_filter.mp heLC).2
  have hzb' := (mem_filter.mp hfLX).2
  have hfresh (u : Vert n) (hu : u ∈ V \ Y) : u ∉ rights M :=
    fun hu' => (mem_sdiff.mp hu).2 (hY hu')
  have heu : (e a).2.2 ∈ D := (hM.allowed _ heM).2.2.1
  have hfv : (f b).2.2 ∈ D := (hM.allowed _ hfM).2.2.1
  have ham : e a ≠ f b := fun heq => hnP (Or.inr (hf'.2.symm.trans (congrArg (fun e => e.2.2) heq).symm))
  have hr₁ : coloured X V D (x,y a,(e a).2.2) :=
    ⟨hx, (mem_sdiff.mp hya').1, heu, colour_step x (hDI heu)⟩
  have hr₂ : coloured X V D ((e a).1,step a b,(f b).2.2) := by
    rw [he'.2, hf'.2]
    exact ⟨hPA ha, (mem_sdiff.mp hmid).1, hCD (hPB hb), colour_step a (hDI (hCD (hPB hb)))⟩
  have hr₃ : coloured X V D ((f b).1,z b,c) :=
    ⟨(hM.allowed _ hfM).1, (mem_sdiff.mp hzb').1, hCD hc, colour_step _ (hDI (hCD hc))⟩
  obtain ⟨M', hm', hcard, hl, hcs, hr⟩ := rotate hM heM hfM ham x c
    (y a) (step a b) (z b) hxM hcM (hfresh _ hya') (hfresh _ hmid) (hfresh _ hzb')
    (fun h => hnP (Or.inl h.symm)) (fun h => hnQ (Or.inr h)) (fun h => hnQ (Or.inl h))
    hr₁ hr₂ hr₃
  refine ⟨M', x, c, {y a, step a b, z b}, hm', hcard, hl, hcs, ?_, ?_⟩
  · exact hr.trans (union_subset (subset_union_right) (hY.trans subset_union_left))
  · exact (card_insert_le _ _).trans (by have := card_le_two (a := step a b) (b := z b); omega)

end Repair

section NearDense

variable {n : ℕ}

private theorem degree_right_loss (V Y : Finset (Vert n)) (X : Finset (Vert n)) (c : ℕ) :
    (X.filter fun a => step a c ∈ V).card ≤
      (X.filter fun a => step a c ∈ V \ Y).card + Y.card := by
  have h : (X.filter fun a => step a c ∈ Y).card ≤ Y.card :=
    card_le_card_of_injOn _ (fun _ hx => (mem_filter.mp hx).2) (step_inj_left c).injOn
  have hs : (X.filter fun a => step a c ∈ V) ⊆
      (X.filter fun a => step a c ∈ V \ Y) ∪ (X.filter fun a => step a c ∈ Y) := by
    intro a ha
    simp only [mem_filter, mem_sdiff, mem_union] at ha ⊢
    tauto
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add_left h _)

private theorem delete_at_most_one {α : Type*} [DecidableEq α] (A S S' : Finset α) (a : α)
    (h : S' ⊆ insert a S) : (A \ S).card ≤ (A \ S').card + 1 := by
  have hsub : A \ S ⊆ insert a (A \ S') := by
    intro x hx
    by_cases hxa : x = a
    · exact mem_insert.mpr (Or.inl hxa)
    · apply mem_insert_of_mem
      have hh := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hh.1, fun hs => hh.2 ((mem_insert.mp (h hs)).resolve_left hxa)⟩
  exact (card_le_card hsub).trans (card_insert_le _ _)

set_option maxHeartbeats 1500000 in
private theorem repair_several {X V Y : Finset (Vert n)} {C D : Finset ℕ}
    {l : ℝ} (hl : 10 ≤ l) (hCD : C ⊆ D) (hDI : D ⊆ palette n)
    (hDC : ((D \ C).card : ℝ) ≤ l)
    (hcut : ∀ F : Finset (Vert n), F.card ≤ 7 →
      ∀ A ⊆ X, ∀ B ⊆ C, l ≤ (A.card : ℝ) → l ≤ (B.card : ℝ) →
        2*A.card + 2*B.card < (link (V \ (Y ∪ F)) A B).card)
    (A : Finset (Vert n)) (B : Finset ℕ) (hAX : A ⊆ X) (hBC : B ⊆ C)
    (hA : ∀ x ∈ A, 4*l ≤ (((C.filter fun b => step x b ∈ V \ Y).card : ℝ)))
    (hB : ∀ c ∈ B, 4*l ≤ (((X.filter fun a => step a c ∈ V \ Y).card : ℝ)))
    (k : ℕ) (M : Finset (EEdge n)) (F : Finset (Vert n))
    (hM : Valid (coloured X V D) M) (hF : rights M ⊆ Y ∪ F)
    (hFk : F.card+3*k ≤ 7) (hAk : k ≤ (A \ lefts M).card) (hBk : k ≤ (B \ labels M).card) :
    ∃ M', Valid (coloured X V D) M' ∧ M'.card = M.card+k := by
  induction k generalizing M F with
  | zero => exact ⟨M, hM, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A \ lefts M).card by omega)
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (B \ labels M).card by omega)
    obtain ⟨hxA, hxM⟩ := mem_sdiff.mp hx
    obtain ⟨hcB, hcM⟩ := mem_sdiff.mp hc
    have heq : (V \ Y) \ F = V \ (Y ∪ F) := by
      ext z
      simp only [mem_sdiff, mem_union, not_or]
      tauto
    have hF7 : (F.card : ℝ) ≤ 7 := by exact_mod_cast (show F.card ≤ 7 by omega)
    have hxdeg : l ≤ (((C.filter fun b => step x b ∈ V \ (Y ∪ F)).card : ℝ)) := by
      have h := local_reserve_loss (V\Y) F C (hCD.trans hDI) x
      rw [heq] at h
      have hh : (((C.filter fun b => step x b ∈ V \ Y).card : ℝ)) ≤
          ((C.filter fun b => step x b ∈ V \ (Y ∪ F)).card : ℝ) + F.card := by exact_mod_cast h
      linarith [hA x hxA]
    have hcdeg : l + ((D \ C).card : ℝ) ≤
        (((X.filter fun a => step a c ∈ V \ (Y ∪ F)).card : ℝ)) := by
      have h := degree_right_loss (V\Y) F X c
      rw [heq] at h
      have hh : (((X.filter fun a => step a c ∈ V \ Y).card : ℝ)) ≤
          ((X.filter fun a => step a c ∈ V \ (Y ∪ F)).card : ℝ) + F.card := by exact_mod_cast h
      linarith [hB c hcB]
    obtain ⟨M', u, b, T, hm', hcard, hxs, hcs, hrs, ht⟩ :=
      repair_one hM hF hCD hDI x c (hAX hxA) (hBC hcB) hxM hcM hxdeg hcdeg (hcut F (by omega))
    have hsub : rights M' ⊆ Y ∪ (F ∪ T) := by simpa [union_assoc] using hrs
    have hcardFT := card_union_le F T
    have haa := delete_at_most_one A (lefts M) (lefts M') u hxs
    have hbb := delete_at_most_one B (labels M) (labels M') b hcs
    obtain ⟨M'', hm'', hcard'⟩ := ih M' (F ∪ T) hm' hsub (by omega) (by omega) (by omega)
    exact ⟨M'', hm'', by omega⟩

set_option maxHeartbeats 2000000 in
private theorem near_dense {X V : Finset (Vert n)} {C D : Finset ℕ} {s : ℕ} {d l : ℝ}
    (hd : 10 ≤ d) (hl : 10 ≤ l) (hCD : C ⊆ D) (hDI : D ⊆ palette n)
    (hX : X.card = s) (hD : D.card = s)
    (hDC : ((D \ C).card : ℝ) ≤ l)
    (hcol : ∀ W ⊆ D, d < (W.card : ℝ) →
      ∃ c ∈ W, 2*l < (((X.filter fun a => step a c ∈ V).card : ℝ)))
    (hbadX : ∀ Y : Finset (Vert n), Y.card ≤ s →
      (((X.filter fun a => ((C.filter fun b => step a b ∈ V \ Y).card : ℝ) < 4*l).card : ℝ)) < d/2)
    (hbadD : ∀ Y : Finset (Vert n), Y.card ≤ s →
      (((D.filter fun c => c ∉ C ∨ ((X.filter fun a => step a c ∈ V \ Y).card : ℝ) < 4*l).card : ℝ)) ≤ l)
    (hcut : ∀ Y : Finset (Vert n), Y.card ≤ s+7 →
      ∀ A ⊆ X, ∀ B ⊆ C, l ≤ (A.card : ℝ) → l ≤ (B.card : ℝ) →
        2*A.card + 2*B.card < (link (V \ Y) A B).card) :
    ∃ M, Valid (coloured X V D) M ∧ ((s-M.card : ℕ) : ℝ) ≤ d := by
  obtain ⟨M, _, hM, hmax⟩ := largest_matching (R := coloured X V D) (X ×ˢ (V ×ˢ D))
  by_contra! h
  have hdef := (h M hM)
  obtain ⟨hMX, hMY, hMD⟩ := matching_subsets hM
  have hle : M.card ≤ s := by
    rw [← hM.card_lefts, ← hX]
    exact card_le_card hMX
  let Y := rights M
  have hY : Y.card ≤ s := by rwa [hM.card_rights]
  let W := D \ labels M
  have hW : W.card = s-M.card := by rw [card_sdiff_of_subset hMD, hD, hM.card_labels]
  obtain ⟨c, hc, hdeg⟩ := hcol W sdiff_subset (by rwa [hW])
  obtain ⟨hcD, hcM⟩ := mem_sdiff.mp hc
  let badD := D.filter fun c => c ∉ C ∨ ((X.filter fun a => step a c ∈ V \ Y).card : ℝ) < 4*l
  let J := M.filter fun e => e.2.2 ∈ badD
  have hJ := hM.mono (show J ⊆ M from filter_subset _ _)
  have hJc : (J.card : ℝ) ≤ l := by
    have hs : labels J ⊆ badD := by
      intro c hc
      obtain ⟨e, he, rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp he).2
    exact (Nat.cast_le.mpr ((le_of_eq hJ.card_labels.symm).trans (card_le_card hs))).trans (hbadD Y hY)
  let N := X.filter fun a => step a c ∈ V
  have hgood : ∃ x ∈ N, x ∉ lefts J ∧ step x c ∉ rights J := by
    by_contra! h
    let T := N.filter fun a => step a c ∈ rights J
    have hT : T.card ≤ (rights J).card :=
      card_le_card_of_injOn (step · c) (fun _ ha => (mem_filter.mp ha).2) (step_inj_left c).injOn
    have hsub : N ⊆ lefts J ∪ T := by
      intro a ha
      by_cases hal : a ∈ lefts J
      · exact mem_union_left _ hal
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,h a ha hal⟩)
    have hh := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
    rw [hJ.card_lefts, hJ.card_rights] at hh
    have hh' : (N.card : ℝ) ≤ (J.card : ℝ)+(J.card : ℝ) := by exact_mod_cast hh
    linarith
  obtain ⟨x, hx, hxJ, hyJ⟩ := hgood
  obtain ⟨hxX, hyV⟩ := mem_filter.mp hx
  let y := step x c
  let R := M.filter fun e => e.1 = x ∨ e.2.1 = y
  have hRM : R ⊆ M := filter_subset _ _
  have hR : R.card ≤ 2 := by
    exact filter_two M (fun e => e.1 = x) (fun e => e.2.1 = y)
      (filter_one M Prod.fst x hM.leftInj) (filter_one M (fun e => e.2.1) y hM.rightInj)
  have hRgood : ∀ b ∈ labels R, b ∈ C ∧
      4*l ≤ (((X.filter fun a => step a b ∈ V \ Y).card : ℝ)) := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    obtain ⟨heM, her⟩ := mem_filter.mp he
    have hnot : e.2.2 ∉ badD := by
      intro hb
      have heJ : e ∈ J := mem_filter.mpr ⟨heM,hb⟩
      rcases her with hx | hy
      · exact hxJ (hx ▸ mem_image_of_mem _ heJ)
      · apply hyJ
        change y ∈ rights J
        rw [← hy]
        exact mem_image_of_mem _ heJ
    have hh := (hM.allowed _ heM).2.2.1
    have hbad : ¬ (e.2.2 ∉ C ∨ ((X.filter fun a => step a e.2.2 ∈ V \ Y).card : ℝ) < 4*l) :=
      fun hb => hnot (mem_filter.mpr ⟨hh,hb⟩)
    simpa using hbad
  let M₀ := M \ R
  have hx₀ : x ∉ lefts M₀ := by
    intro hx
    obtain ⟨e, he, hxe⟩ := mem_image.mp hx
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,Or.inl hxe⟩)
  have hy₀ : y ∉ rights M₀ := by
    intro hy
    obtain ⟨e, he, hye⟩ := mem_image.mp hy
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,Or.inr hye⟩)
  have hc₀ : c ∉ labels M₀ := fun hh => hcM (image_subset_image sdiff_subset hh)
  let e : EEdge n := (x,y,c)
  let M₁ := insert e M₀
  have hm₁ : Valid (coloured X V D) M₁ := (hM.mono sdiff_subset).add
    ⟨hxX,hyV,hcD,colour_step x (hDI hcD)⟩ hx₀ hy₀ hc₀
  have hcard₁ : M₁.card = M.card-R.card+1 := by
    dsimp [M₁,M₀]
    rw [card_insert_of_notMem (new_mem hx₀), card_sdiff_of_subset hRM]
  let A := X.filter fun a => 4*l ≤ (((C.filter fun b => step a b ∈ V \ Y).card : ℝ))
  have hAavail : R.card ≤ (A \ lefts M₁).card := by
    have hsub : lefts M₁ ⊆ insert x (lefts M) := by
      rw [image_insert_lefts]
      exact insert_subset (mem_insert_self _ _) ((image_subset_image sdiff_subset).trans (subset_insert _ _))
    have hdel := delete_at_most_one A (lefts M) (lefts M₁) x hsub
    let U := X \ lefts M
    have hU : U.card = s-M.card := by rw [card_sdiff_of_subset hMX, hX, hM.card_lefts]
    let badX := X.filter fun a => (((C.filter fun b => step a b ∈ V \ Y).card : ℝ)) < 4*l
    have hcover : U ⊆ (A \ lefts M) ∪ badX := by
      intro a ha
      obtain ⟨haX,haM⟩ := mem_sdiff.mp ha
      by_cases hg : 4*l ≤ (((C.filter fun b => step a b ∈ V \ Y).card : ℝ))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨haX,hg⟩,haM⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨haX,lt_of_not_ge hg⟩)
    have hh := (card_le_card hcover).trans (card_union_le _ _)
    have hh' : (U.card : ℝ) ≤ ((A \ lefts M).card : ℝ)+badX.card := by exact_mod_cast hh
    have hd' : d < (U.card : ℝ) := by rwa [hU]
    have hdb := hbadX Y hY
    have hav : 3 ≤ (A \ lefts M).card := by
      by_contra! hb
      have hb' : (((A \ lefts M).card : ℝ)) ≤ 2 := by exact_mod_cast (show (A \ lefts M).card ≤ 2 by omega)
      linarith
    omega
  have hBavail : R.card ≤ (labels R \ labels M₁).card := by
    have hBdis : Disjoint (labels R) (labels M₁) := by
      rw [Finset.disjoint_left]
      intro b hb hb'
      obtain ⟨e', he', rfl⟩ := mem_image.mp hb
      have h₀ := avoid_image hM.labelInj (hRM he') rfl he'
      rw [image_insert_labels] at hb'
      rcases mem_insert.mp hb' with heq | hm'
      · apply hcM
        change e.2.2 ∈ labels M
        rw [← heq]
        exact mem_image_of_mem _ (hRM he')
      · exact h₀ hm'
    rw [sdiff_eq_left.mpr hBdis, (hM.mono hRM).card_labels]
  have htarget : rights M₁ ⊆ Y ∪ ({y} : Finset (Vert n)) := by
    rw [image_insert_rights]
    exact insert_subset (mem_union_right _ (mem_singleton_self _))
      ((image_subset_image sdiff_subset).trans subset_union_left)
  have hcut' (F : Finset (Vert n)) (hF : F.card ≤ 7) := hcut (Y ∪ F)
    (le_trans (card_union_le _ _) (by omega : Y.card+F.card ≤ s+7))
  obtain ⟨M₂, hm₂, hm₂c⟩ := repair_several hl hCD hDI hDC hcut'
    A (labels R) (filter_subset _ _) (fun c hc => (hRgood c hc).1)
    (fun x hx => (mem_filter.mp hx).2) (fun c hc => (hRgood c hc).2)
    R.card M₁ {y} hm₁ htarget (by simp; omega) hAavail hBavail
  have hsub₂ : M₂ ⊆ X ×ˢ (V ×ˢ D) := by
    intro e he
    have hh := hm₂.allowed e he
    exact mem_product.mpr ⟨hh.1, mem_product.mpr ⟨hh.2.1, hh.2.2.1⟩⟩
  have hle₂ := hmax M₂ hsub₂ hm₂
  have hRle := card_le_card hRM
  omega

end NearDense

section Complete

variable {n : ℕ}

private theorem full_of_matches {X Y : Finset (Vert n)} {D : Finset ℕ}
    {M : Finset (EEdge n)} (hM : Valid (coloured X Y D) M) (hcard : M.card = X.card) :
    ∃ m : Vert n → Vert n, (∀ x ∈ X, m x ∈ Y) ∧ Set.InjOn m ↑X ∧
      (∀ x ∈ X, colour x (m x) ∈ D) ∧ Set.InjOn (fun x => colour x (m x)) ↑X := by
  have heq : lefts M = X := eq_of_subset_of_card_le (matching_subsets hM).1
    (by rw [hM.card_lefts, hcard])
  have hp (x : Vert n) (hx : x ∈ X) : ∃ e ∈ M, e.1 = x := by
    have hh : x ∈ lefts M := heq ▸ hx
    exact mem_image.mp hh
  let e (x : Vert n) : EEdge n := if hx : x ∈ X then (hp x hx).choose else (x,x,0)
  have he (x : Vert n) (hx : x ∈ X) : e x ∈ M ∧ (e x).1 = x := by
    simpa [e, hx] using (hp x hx).choose_spec
  refine ⟨fun x => (e x).2.1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hM.allowed _ (he x hx).1).2.1
  · intro x hx y hy hxy
    exact (he x hx).2.symm.trans ((congrArg Prod.fst (hM.rightInj (he x hx).1 (he y hy).1 hxy)).trans (he y hy).2)
  · intro x hx
    have hh := (hM.allowed _ (he x hx).1).2.2
    change colour x (e x).2.1 ∈ D
    have eq := (congrArg (fun u => colour u (e x).2.1) (he x hx).2.symm).trans hh.2
    exact eq.symm ▸ hh.1
  · intro x hx y hy hxy
    have hxe := (hM.allowed _ (he x hx).1).2.2.2
    have hye := (hM.allowed _ (he y hy).1).2.2.2
    rw [(he x hx).2] at hxe
    rw [(he y hy).2] at hye
    have heq := hM.labelInj (he x hx).1 (he y hy).1 (hxe.symm.trans (hxy.trans hye))
    exact (he x hx).2.symm.trans ((congrArg Prod.fst heq).trans (he y hy).2)

private theorem complete_matching {X Z V V₀ : Finset (Vert n)} {C₀ D : Finset ℕ}
    {M₀ : Finset (EEdge n)} {s : ℕ} {a₀ b₀ p E d : ℝ}
    (hM₀ : Valid (coloured X V D) M₀) (hdef : ((s - M₀.card : ℕ) : ℝ) ≤ d)
    (hVZ : Disjoint V Z) (hV₀Z : Disjoint V₀ Z) (hV₀V : Disjoint V₀ V)
    (hX : X.card = s) (hD : D.card = s) (hDI : D ⊆ palette n) (hC₀D : C₀ ⊆ D)
    (hrep : ∀ c ∈ D, 2*b₀+6*d ≤ (((X ×ˢ Z).filter fun z => colour z.1 z.2 = c).card : ℝ))
    (hloc : ∀ x : Vert n, a₀+3*d ≤ (((C₀.filter fun c => step x c ∈ V₀).card : ℝ)))
    (hmix : ForwardMix V₀ p E) (hbridge : ∀ a b : ℝ, a₀ ≤ a → b₀ ≤ b → 3*d*b+2*a < p*a*b-E) :
    ∃ M, Valid (coloured X (V ∪ V₀ ∪ Z) D) M ∧ M.card = s := by
  let t₀ := s - M₀.card
  have grow (t : ℕ) (M : Finset (EEdge n)) (Y : Finset (Vert n))
      (hM : Valid (coloured X (V ∪ V₀ ∪ Z) D) M) (ht : s-M.card = t)
      (htt₀ : t ≤ t₀) (hY : rights M ⊆ V ∪ Y) (hYcard : Y.card ≤ 3*(t₀-t)) :
      ∃ M', Valid (coloured X (V ∪ V₀ ∪ Z) D) M' ∧ M'.card = s := by
    induction t using Nat.strong_induction_on generalizing M Y with
    | h t ih =>
      have hle : M.card ≤ s := by
        rw [← hM.card_lefts, ← hX]
        exact card_le_card (matching_subsets hM).1
      by_cases hz : t = 0
      · exact ⟨M, hM, by omega⟩
      have hYr : (Y.card : ℝ) ≤ 3*d := by
        have hY' : Y.card ≤ 3*t₀ := by omega
        have hY'' : (Y.card : ℝ) ≤ 3 * (t₀ : ℝ) := by exact_mod_cast hY'
        linarith
      obtain ⟨M', Y', hm', hc', hy', hyc⟩ := finish_one hM hY hYr hVZ hV₀Z hV₀V
        hX hD (by omega) hDI hC₀D hrep hloc hmix hbridge
      exact ih (t-1) (by omega) M' Y' hm' (by omega) (by omega) hy' (by omega)
  have hM : Valid (coloured X (V ∪ V₀ ∪ Z) D) M₀ := by
    refine ⟨?_, hM₀.leftInj, hM₀.rightInj, hM₀.labelInj⟩
    intro e he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hM₀.allowed _ he
    exact ⟨h₁, mem_union_left _ (mem_union_left _ h₂), h₃, h₄⟩
  exact grow t₀ M₀ ∅ hM rfl le_rfl (by simpa using (matching_subsets hM₀).2.1) (by simp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem near_matching {X V : Finset (Vert n)} {C D : Finset ℕ}
    {s : ℕ} {ξ η ε p : ℝ}
    (hn : 0 < n) (hx : 0 < ξ) (he : 0 < ε) (hp : 0 < p) (hp' : p ≤ 1) (hη : 0 ≤ η)
    (hξε : ξ ≤ ε^4/1000000) (hηε : η ≤ ε^4/1000000) (hep : ε ≤ p^4/1000000)
    (hsize : 162000 ≤ ξ^32*(n:ℝ))
    (hs : (s:ℝ) = ε*n) (hX : X.card = s) (hD : D.card = s)
    (hCD : C ⊆ D) (hDI : D ⊆ palette n)
    (hC : (1-η)*ε*n - ξ*n ≤ (C.card : ℝ))
    (hV : ForwardMix V p (ξ^8*(n:ℝ)^2))
    (hcol : ColourMix C n ((1-η)*ε) (ξ^8*(n:ℝ)^2)) :
    ∃ M, Valid (coloured X V D) M ∧ ((s-M.card : ℕ) : ℝ) ≤ ξ*n/100 := by
  let N := (n : ℝ)
  let S := (s : ℝ)
  let r := (1-η)*ε
  let d := ξ*N/100
  let l := p*S/20
  let E := ξ^8*N^2
  have hs' : S = ε*N := hs
  have hnR : 0 < N := by dsimp [N]; positivity
  have hS : 0 < S := by rw [show S = ε*N from hs]; positivity
  have hεp : ε ≤ p := by
    have hh := pow_le_of_le_one hp.le hp' (show (4:ℕ) ≠ 0 by omega)
    linarith
  have hε1 := hεp.trans hp'
  have hε4 : ε^4 ≤ p*ε := by
    calc ε^4 ≤ ε^2 := pow_le_pow_of_le_one he.le hε1 (by omega)
      _ ≤ p*ε := by simpa [pow_two] using mul_le_mul_of_nonneg_right hεp he.le
  have hξsmall : ξ ≤ p*ε/1000000 :=
    hξε.trans (div_le_div_of_nonneg_right hε4 (by norm_num))
  have hηsmall : η ≤ p/1000000 := by
    have h := pow_le_of_le_one he.le hε1 (show (4:ℕ) ≠ 0 by omega)
    linarith
  have hξe : ξ ≤ ε := by
    have h := pow_le_of_le_one he.le hε1 (show (4:ℕ) ≠ 0 by omega)
    linarith
  have hξp := hξe.trans hεp
  have hξ1 := hξp.trans hp'
  have hr : 0 ≤ r := by
    have hh : η ≤ 1 := hηsmall.trans (by linarith)
    exact mul_nonneg (sub_nonneg.mpr hh) he.le
  have hr' : r ≤ ε := by dsimp [r]; nlinarith only [mul_nonneg hη he.le]
  have hds : 10 ≤ d := by
    have h := pow_le_of_le_one hx.le hξ1 (show (32:ℕ) ≠ 0 by omega)
    have hh := hsize.trans (mul_le_mul_of_nonneg_right h hnR.le)
    dsimp [d]
    linarith
  have hpl : 100 ≤ p*l := by
    have hh : ξ^3 ≤ p^2*ε := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hx.le hξp 2) hξe hx.le (sq_nonneg p)
    have hh := (pow_le_pow_of_le_one hx.le hξ1 (by omega : 3 ≤ (32:ℕ))).trans hh
    have hg := hsize.trans (mul_le_mul_of_nonneg_right hh hnR.le)
    dsimp [l]
    rw [hs']
    nlinarith only [hg]
  have hln : 0 < l := by dsimp [l]; positivity
  have hl : 10 ≤ l := (show (10:ℝ) ≤ 100 by norm_num).trans
    (hpl.trans (mul_le_of_le_one_left hln.le hp'))
  have hsn : (7 : ℝ) ≤ S := by
    dsimp [l] at hl
    have hh := mul_le_of_le_one_left hS.le hp'
    linarith
  have hdis : ((D \ C).card : ℝ) ≤ l/100 := by
    have hcard : ((D \ C).card : ℝ) = S - C.card := by
      rw [card_sdiff_of_subset hCD, Nat.cast_sub (card_le_card hCD), hD]
    have hξN := mul_le_mul_of_nonneg_right hξsmall hnR.le
    have hηS := mul_le_mul_of_nonneg_right hηsmall hS.le
    rw [hcard]
    dsimp [l]
    change r*N-ξ*N ≤ (C.card : ℝ) at hC
    dsimp [r] at hC
    rw [hs'] at hηS ⊢
    nlinarith only [hC, hξN, hηS, hx.le, show 0 ≤ p*(ε*N) by positivity]
  have hcsize : S-l/100 ≤ (C.card : ℝ) := by
    rw [card_sdiff_of_subset hCD, Nat.cast_sub (card_le_card hCD), hD] at hdis
    linarith
  have hrS : r*(S+7) ≤ p*l/100 := by
    have hep2 : ε ≤ p^2/1000000 :=
      hep.trans (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hp.le hp' (by omega)) (by norm_num))
    calc
      _ ≤ (p^2/1000000)*(2*S) := mul_le_mul (hr'.trans hep2) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by dsimp [l]; nlinarith only [show 0 ≤ p^2*S by positivity]
  have hE1 : E ≤ l*d/100 := by
    have h := (pow_le_pow_of_le_one hx.le hξ1 (by omega : 2 ≤ (8:ℕ))).trans
      (show ξ^2 ≤ (p*ε/1000000)*ξ by simpa [pow_two] using mul_le_mul_of_nonneg_right hξsmall hx.le)
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg N)
    dsimp [E,l,d]
    rw [hs']
    nlinarith only [hh, show 0 ≤ ((p*ε)*ξ)*N^2 by positivity]
  have hE2 : E ≤ p*l^2/100 := by
    have h := (pow_le_pow_of_le_one hx.le hξ1 (by omega : 3 ≤ (8:ℕ))).trans
      (show ξ^3 ≤ (p*ε/1000000)^2*p by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ hx.le hξsmall 2) hξp hx.le (sq_nonneg _))
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg N)
    dsimp [E,l]
    rw [hs']
    nlinarith only [hh, show 0 ≤ p*((p*ε)^2*N^2) by positivity]
  have hpS : p*S = 20*l := by dsimp [l]; ring
  have hlS : l ≤ S := by
    dsimp [l]
    linarith [mul_le_of_le_one_left hS.le hp']
  have hCbig : S/2 ≤ (C.card : ℝ) := by linarith
  have lost (Y A : Finset (Vert n)) (B : Finset ℕ) (hBC : B ⊆ C) :
      p * A.card * B.card - r * A.card * Y.card - 2*E ≤
        ((link (V \ Y) A B).card : ℝ) := by
    have hh : ((link V A B).card : ℝ) ≤ (link (V \ Y) A B).card + (link Y A B).card := by
      exact_mod_cast link_lost V Y A B
    linarith [hV A B (hBC.trans (hCD.trans hDI)), link_colour_bound (Y := Y) (A := A) hBC (hCD.trans hDI) hcol]
  have hUC (Y : Finset (Vert n)) (hY : Y.card ≤ s+7) :
      r*(Y.card : ℝ) ≤ p*l/100 := by
    have hh : (Y.card : ℝ) ≤ S+7 := by
      change ((Y.card : ℝ)) ≤ (s:ℝ)+7
      exact_mod_cast hY
    exact (mul_le_mul_of_nonneg_left hh hr).trans hrS
  refine near_dense (l := l) (d := d) hds hl hCD hDI hX hD (by linarith only [hdis, hln]) ?_ ?_ ?_ ?_
  · intro W hWD hW
    by_contra! h
    have hsum : ((link V X W).card : ℝ) ≤ (W.card : ℝ)*(2*l) := by
      rw [link_sum_right]
      exact (sum_le_sum h).trans_eq (by simp)
    have hh := hV X W (hWD.trans hDI)
    rw [hX] at hh
    change p*S*W.card-E ≤ _ at hh
    have h3 := mul_le_mul_of_nonneg_left hW.le hln.le
    rw [hpS] at hh
    have hpos : 0 < l * (W.card : ℝ) := mul_pos hln (lt_of_lt_of_le (by norm_num) (hds.trans hW.le))
    nlinarith only [hh, hsum, h3, hE1, hpos]
  · intro Y hY
    let A := X.filter fun a => ((C.filter fun b => step a b ∈ V \ Y).card : ℝ) < 4*l
    change (A.card : ℝ) < d/2
    by_contra! ha
    have hsum : ((link (V \ Y) A C).card : ℝ) ≤ (A.card : ℝ)*(4*l) := by
      rw [link_sum_left]
      exact (sum_le_sum fun a ha => (mem_filter.mp ha).2.le).trans_eq (by simp)
    have hh := lost Y A C Subset.rfl
    have h₁ := mul_le_mul_of_nonneg_left hCbig
      (mul_nonneg hp.le (Nat.cast_nonneg A.card))
    have h₂ := mul_le_mul_of_nonneg_right (hUC Y (hY.trans (Nat.le_add_right _ _))) ((Nat.cast_nonneg (α := ℝ) A.card))
    have h₃ := mul_le_mul_of_nonneg_left ha hln.le
    have h₄ := mul_le_mul_of_nonneg_right hp' (mul_nonneg hln.le (Nat.cast_nonneg A.card))
    have h₅ := congrArg (fun z : ℝ => z*(A.card : ℝ)) hpS
    have hpos : 0 < l*(A.card : ℝ) :=
      mul_pos hln ((show 0 < d/2 by linarith only [hds]).trans_le ha)
    nlinarith only [hh, hsum, h₁, h₂, h₃, h₄, h₅, hE1, hpos]
  · intro Y hY
    let B := C.filter fun c => ((X.filter fun a => step a c ∈ V \ Y).card : ℝ) < 4*l
    have hB : (B.card : ℝ) ≤ l/2 := by
      by_contra! hb
      have hsum : ((link (V \ Y) X B).card : ℝ) ≤ (B.card : ℝ)*(4*l) := by
        rw [link_sum_right]
        exact (sum_le_sum fun c hc => (mem_filter.mp hc).2.le).trans_eq (by simp)
      have hh := lost Y X B (filter_subset _ _)
      rw [hX] at hh
      change p*S*B.card-r*S*Y.card-2*E ≤ _ at hh
      have h₁ := mul_le_mul_of_nonneg_right (hUC Y (hY.trans (Nat.le_add_right _ _))) hS.le
      have h₂ := mul_le_mul_of_nonneg_left hb.le hln.le
      have h₃ := mul_le_mul_of_nonneg_right hp' (sq_nonneg l)
      have h₄ := congrArg (fun z : ℝ => z*(B.card : ℝ)) hpS
      have h₅ := congrArg (fun z : ℝ => z*l) hpS
      have hpos := sq_pos_of_pos hln
      nlinarith only [hh, hsum, h₁, h₂, h₃, h₄, h₅, hE2, hpos]
    have hsub : (D.filter fun c => c ∉ C ∨ ((X.filter fun a => step a c ∈ V \ Y).card : ℝ) < 4*l) ⊆
        (D \ C) ∪ B := by
      intro c hc
      obtain ⟨hcD, hc⟩ := mem_filter.mp hc
      by_cases hcC : c ∈ C
      · exact mem_union_right _ (mem_filter.mpr ⟨hcC,hc.resolve_left (not_not_intro hcC)⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hcD,hcC⟩)
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    have hh' : (((D.filter fun c => c ∉ C ∨ ((X.filter fun a => step a c ∈ V \ Y).card : ℝ) < 4*l).card : ℝ))
        ≤ ((D \ C).card : ℝ) + B.card := by exact_mod_cast hh
    linarith only [hh', hB, hdis, hln]
  · intro Y hY A _ B hBC hA hB
    have hh := lost Y A B hBC
    have h₁ := mul_le_mul_of_nonneg_right (hUC Y hY) ((Nat.cast_nonneg (α := ℝ) A.card))
    have h₂ := mul_le_mul_of_nonneg_left hB (mul_nonneg hp.le (Nat.cast_nonneg A.card))
    have h₃ := mul_le_mul_of_nonneg_left hA (mul_nonneg hp.le (Nat.cast_nonneg B.card))
    have h₄ := mul_le_mul hA hB hln.le (Nat.cast_nonneg _)
    have h₅ := mul_le_mul_of_nonneg_left h₄ hp.le
    have h₆ := mul_le_mul_of_nonneg_right hpl ((Nat.cast_nonneg (α := ℝ) A.card))
    have h₇ := mul_le_mul_of_nonneg_right hpl ((Nat.cast_nonneg (α := ℝ) B.card))
    have hpos : 0 < p*(A.card : ℝ)*(B.card : ℝ) :=
      mul_pos (mul_pos hp (hln.trans_le hA)) (hln.trans_le hB)
    have hh' : (2*(A.card : ℝ) + 2*(B.card : ℝ)) < ((link (V \ Y) A B).card : ℝ) := by
      nlinarith only [hh, h₁, h₂, h₃, h₅, h₆, h₇, hE2, hpos]
    exact_mod_cast hh'

end Complete

private theorem hierarchy_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {k : ℕ}
    (hk : k ≤ 1000000) : x^1000000 / 1000000 ≤ x^k / 1000000 :=
  div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hx' hk) (by norm_num)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem solution_aux : OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R2.H2 := by
  refine ⟨1000000, by omega, ?_⟩
  intro n s p ε η μ ξ hξ hμ hη hε hp hp' hn hs h1 h2 h3 h4 h5
  dsimp only
  intro Ω _ w V V₀ C C₀ hw ht hdis hV hC h₀
  let N := (n : ℝ)
  let r := (1-η)*ε
  have hN : 0 < N := by dsimp [N]; positivity
  have h5' := h5.trans (hierarchy_le hp.le hp' (by omega : 4 ≤ 1000000))
  have hεp : ε ≤ p := by
    have hh := h5.trans (hierarchy_le hp.le hp' (show 1 ≤ 1000000 by omega))
    norm_num at hh
    linarith only [hh,hp]
  have hε1 := hεp.trans hp'
  have h4' := h4.trans (hierarchy_le hε.le hε1 (by omega : 4 ≤ 1000000))
  have hηε : η ≤ ε := by
    have hh := h4.trans (hierarchy_le hε.le hε1 (show 1 ≤ 1000000 by omega))
    norm_num at hh
    linarith only [hh,hε]
  have hη1 := hηε.trans hε1
  have hμη : μ ≤ η := by
    have hh := h3.trans (hierarchy_le hη.le hη1 (show 1 ≤ 1000000 by omega))
    norm_num at hh
    linarith only [hh,hη]
  have hμ1 := hμη.trans hη1
  have h2' := h2.trans (hierarchy_le hμ.le hμ1 (by omega : 4 ≤ 1000000))
  have hξμ : ξ ≤ μ := by
    have hh := h2.trans (hierarchy_le hμ.le hμ1 (show 1 ≤ 1000000 by omega))
    norm_num at hh
    linarith only [hh,hμ]
  have hξε : ξ ≤ ε^4/1000000 :=
    h2'.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hμ.le (hμη.trans hηε) 4) (by norm_num))
  have hξ1 := hξμ.trans hμ1
  have hsize : 162000 ≤ ξ^32*N := by
    have hh : 1/N ≤ ξ^32/1000000 :=
      h1.trans (hierarchy_le hξ.le hξ1 (by omega : 32 ≤ 1000000))
    have hh' := (div_le_div_iff₀ hN (by norm_num : (0:ℝ)<1000000)).mp hh
    linarith only [hh']
  have hr : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hη1) hε.le
  have hr' : r ≤ 1 := (mul_le_of_le_one_left hε.le (by linarith only [hη] : 1-η ≤ 1)).trans hε1
  obtain ⟨G, hG, hgood⟩ := good_reservoirs w V V₀ C C₀ hn hp.le hp' hr hr' hμ.le hμ1 hξ hξ1
    hsize hw ht (fun ω => (hdis ω).2.1) (fun ω => (hdis ω).2.2.1)
    (by
      intro A
      convert hV A using 2)
    (by
      intro B hB
      convert hC B hB using 2)
    (by
      intro A B hB
      convert h₀ A B hB using 2)
  refine ⟨G, hG, ?_⟩
  intro ω hω X Z D _ hXZ hX hrep hDI hD hCsub
  obtain ⟨hv, hv₀, hc, hcs, hl⟩ := hgood ω hω
  have hCX : C ω ⊆ D := fun c h => hCsub (mem_union_left _ h)
  have hC₀X : C₀ ω ⊆ D := fun c h => hCsub (mem_union_right _ h)
  obtain ⟨M, hM, hdef⟩ := near_matching hn hξ hε hp hp' hη.le hξε h4' h5' hsize hs hX hD hCX
    hDI hcs hv hc
  let d := ξ*N/100
  let a₀ := μ^2*N/4
  let b₀ := ξ*N/4
  have hξ3 : ξ ≤ μ^3/1000000 := h2.trans (hierarchy_le hμ.le hμ1 (by omega : 3 ≤ 1000000))
  have hξ2 : ξ ≤ μ^2/1000000 := h2.trans (hierarchy_le hμ.le hμ1 (by omega : 2 ≤ 1000000))
  have hμξN : 32 ≤ μ*ξ*N := by
    have hpow : ξ^32 ≤ μ*ξ := by
      exact (pow_le_pow_of_le_one hξ.le hξ1 (by omega : 2 ≤ (32:ℕ))).trans
        (by simpa [pow_two, mul_comm] using mul_le_mul_of_nonneg_right hξμ hξ.le)
    linarith only [hsize.trans (mul_le_mul_of_nonneg_right hpow hN.le)]
  have herror : ξ^8*N^2 ≤ μ*a₀*b₀/4 := by
    have hpow : ξ^8 ≤ μ^3/1000000*ξ := by
      calc _ ≤ ξ^2 := pow_le_pow_of_le_one hξ.le hξ1 (by omega)
        _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hξ3 hξ.le
    have hh := mul_le_mul_of_nonneg_right hpow (sq_nonneg N)
    dsimp [a₀, b₀]
    nlinarith only [hh, show 0 ≤ μ^3*ξ*N^2 by positivity]
  have hbridge (a b : ℝ) (ha : a₀ ≤ a) (hb : b₀ ≤ b) :
      3*d*b + 2*a < μ*a*b-ξ^8*N^2 := by
    have ha' : 0 < a := (by dsimp [a₀]; positivity : 0 < a₀).trans_le ha
    have hb' : 0 < b := (by dsimp [b₀]; positivity : 0 < b₀).trans_le hb
    have h₁ : 3*d ≤ μ*a/4 := by
      have hh := mul_le_mul_of_nonneg_right hξ3 hN.le
      have he := mul_le_mul_of_nonneg_left ha hμ.le
      dsimp [d,a₀] at he ⊢
      nlinarith only [hh, he, show 0 ≤ μ^3*N by positivity]
    have h₂ : 2 ≤ μ*b/4 := by
      have he := mul_le_mul_of_nonneg_left hb hμ.le
      dsimp [b₀] at he
      linarith only [he, hμξN]
    have h₃ : μ*a₀*b₀/4 ≤ μ*a*b/4 := by
      gcongr <;> positivity
    have hpos : 0 < μ*a*b := by positivity
    nlinarith only [herror, h₃, hpos,
      mul_le_mul_of_nonneg_right h₁ hb'.le, mul_le_mul_of_nonneg_right h₂ ha'.le]
  have hloc : ∀ x : Vert n, a₀ + 3*d ≤ (((C₀ ω).filter fun c => step x c ∈ V₀ ω).card : ℝ) := by
    intro x
    have hxx := mul_le_mul_of_nonneg_right hξ2 hN.le
    dsimp [a₀,d]
    nlinarith only [hl x, hxx, show 0 ≤ μ^2*N by positivity]
  have hrep' : ∀ c ∈ D, 2*b₀+6*d ≤ (((X ×ˢ Z).filter fun z => colour z.1 z.2 = c).card : ℝ) := by
    intro c hc
    have hh := hrep c (hDI hc)
    have hh' : ξ*N ≤ (((X ×ˢ Z).filter fun z => colour z.1 z.2 = c).card : ℝ) := by
      convert hh using 3
      exact filter_congr (fun _ _ => Iff.rfl)
    dsimp [b₀,d]
    linarith only [hh', show 0 ≤ ξ*N by positivity]
  have hZV : Disjoint Z (V ω ∪ V₀ ω) := Disjoint.mono_left subset_union_right hXZ
  obtain ⟨M', hm', hmcard⟩ := complete_matching hM hdef
    (Disjoint.mono_right subset_union_left hZV).symm
    (Disjoint.mono_right subset_union_right hZV).symm
    (hdis ω).1.symm hX hD hDI hC₀X hrep' hloc hv₀ hbridge
  exact full_of_matches hm' (hmcard.trans hX.symm)


end

end OMA.CaseAFinishing

theorem OMA.solution : OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R2.H2 :=
  OMA.CaseAFinishing.solution_aux
