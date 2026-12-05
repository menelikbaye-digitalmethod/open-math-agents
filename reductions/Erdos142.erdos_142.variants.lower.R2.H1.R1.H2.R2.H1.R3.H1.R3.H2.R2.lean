import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3

/-!
Use four consecutive blocks, each split into its four residue classes.
An arithmetic progression confined to one block is detected by two
integer identities on its four residue and quotient coordinates.
A cube bound for one dense block is sufficient. A ternary construction
gives the three-term lower bound used to handle all sparse blocks.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard maxCard_monotone)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

private theorem ternary_sets (m : ℕ) :
    ∃ S : Finset ℕ, S ⊆ range (3 ^ m) ∧ S.card = 2 ^ m ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2 * y → x = y := by
  induction m with
  | zero => exact ⟨{0}, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, hsub, hcard, hmid⟩ := ih
    let D₀ := S.image (fun u => 3 * u)
    let D₁ := S.image (fun u => 3 * u + 1)
    have hd : Disjoint D₀ D₁ := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hy
      omega
    have decode (x : ℕ) (hx : x ∈ D₀ ∪ D₁) :
        ∃ u ∈ S, ∃ e : ℕ, e ≤ 1 ∧ x = 3 * u + e := by
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        exact ⟨u, hu, 0, by decide, by simp⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        exact ⟨u, hu, 1, by decide, rfl⟩
    refine ⟨D₀ ∪ D₁, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, e, he, rfl⟩ := decode x hx
      have hu' := Finset.mem_range.mp (hsub hu)
      rw [Finset.mem_range, pow_succ]
      omega
    · have hc₀ : D₀.card = S.card := Finset.card_image_of_injective _ (by
        intro a b h
        dsimp at h
        omega)
      have hc₁ : D₁.card = S.card := Finset.card_image_of_injective _ (by
        intro a b h
        dsimp at h
        omega)
      rw [Finset.card_union_of_disjoint hd, hc₀, hc₁, hcard, pow_succ]
      omega
    · intro x hx y hy z hz heq
      obtain ⟨u, hu, e, he, rfl⟩ := decode x hx
      obtain ⟨v, hv, f, hf, rfl⟩ := decode y hy
      obtain ⟨w, hw, g, hg, rfl⟩ := decode z hz
      have digits : e = f ∧ g = f := by
        interval_cases e <;> interval_cases f <;> interval_cases g <;> omega
      have uv : u = v := hmid u hu v hv w hw (by omega)
      rw [digits.1, uv]

theorem ternary_lower_bound : ∀ N : ℕ, N ≤ 3 * (r 3 N) ^ 2 := by
  intro N
  by_cases hN : N = 0
  · simp [hN]
  let m := Nat.log 3 N
  have hlo : 3 ^ m ≤ N := Nat.pow_log_le_self _ hN
  have hhi : N < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨S, hsub, hcard, hmid⟩ := ternary_sets m
  let T := S.image (fun u => u + 1)
  have hT : T ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hu' := Finset.mem_range.mp (hsub hu)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : (T : Set ℕ).IsAPOfLengthFree 3 := by
    apply free_of_noAP (by decide)
    rintro ⟨a, d, hd, hmem⟩
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (hmem 0 (by decide))
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp (hmem 1 (by decide))
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp (hmem 2 (by decide))
    have hxy := hmid x hx y hy z hz (by omega)
    omega
  have hc : T.card = 2 ^ m := (Finset.card_image_of_injective _ (by
    intro a b h
    dsimp at h
    omega)).trans hcard
  have hr : 2 ^ m ≤ r 3 N := hc ▸ card_le_maxCard hT hfree
  calc
    N ≤ 3 ^ (m + 1) := hhi.le
    _ = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
    _ ≤ 3 * 4 ^ m := by gcongr; decide
    _ = 3 * (2 ^ m) ^ 2 := by rw [pow_two, ← mul_pow]; norm_num
    _ ≤ 3 * (r 3 N) ^ 2 := by gcongr

private theorem extremal_four (N : ℕ) :
    ∃ T : Finset ℕ, T ⊆ Icc 1 N ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧ T.card = r 4 N := by
  let E : Set ℕ := {Finset.card T | (T : Finset ℕ) (_ : T ⊆ Icc 1 N)
    (_ : (T : Set ℕ).IsAPOfLengthFree 4)}
  have hne : E.Nonempty :=
    ⟨0, ∅, empty_subset _, free_of_noAP (by decide) (by
      rintro ⟨a, d, hd, hmem⟩
      simpa using hmem 0 (by decide)), rfl⟩
  have hbdd : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    simpa using Finset.card_le_card hT
  obtain ⟨T, hT, hf, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨T, hT, hf, hcard⟩

private theorem forbid_four {A : Finset ℕ} (hf : (A : Set ℕ).IsAPOfLengthFree 4)
    (a d : ℕ) (hd : 0 < d) (hmem : ∀ i < 4, a + i * d ∈ A) : False := by
  let f : ℕ → ℕ := fun i => a + i * d
  let S := (range 4).image f
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.mul_right_cancel hd (Nat.add_left_cancel h)
  have hc : S.card = 4 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_range]
  have hs : (S : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (S : Set ℕ).IsAPOfLength 4 := by
    refine ⟨a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq]
      simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hc
    · ext x
      simp [S, f, mul_comm]
  exact (by decide : ¬ (4 : ℕ∞) ≤ 1) (hf _ hs hap)

private theorem forbid_midpoints {A : Finset ℕ} (hf : (A : Set ℕ).IsAPOfLengthFree 4)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hne : a ≠ b) (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine forbid_four hf a (b - a) (by omega) (fun k hk => ?_)
    interval_cases k
    · simpa using ha
    · rwa [show a + 1 * (b - a) = b by omega]
    · rwa [show a + 2 * (b - a) = c by omega]
    · rwa [show a + 3 * (b - a) = d by omega]
  · refine forbid_four hf d (c - d) (by omega) (fun k hk => ?_)
    interval_cases k
    · simpa using hd
    · rwa [show d + 1 * (c - d) = c by omega]
    · rwa [show d + 2 * (c - d) = b by omega]
    · rwa [show d + 3 * (c - d) = a by omega]

private theorem grid_partition {M : ℕ} (hM : 0 < M) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 (4 * 4 * M)) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ((range M).filter (fun u => 1 + i.val * (4 * M) + j.val + u * 4 ∈ A)).card) = A.card := by
  let f (p : (Fin 4 × Fin 4) × ℕ) := 1 + p.1.1.val * (4 * M) + p.1.2.val + p.2 * 4
  have count :
      (∑ i : Fin 4, ∑ j : Fin 4,
        ((range M).filter (fun u => 1 + i.val * (4 * M) + j.val + u * 4 ∈ A)).card) =
        (((univ ×ˢ univ) ×ˢ range M).filter (fun p => f p ∈ A)).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_filter]
  rw [count]
  refine Finset.card_bij (fun p _ => f p) (fun _ hp => (Finset.mem_filter.mp hp).2) ?_ ?_
  · rintro ⟨⟨i, j⟩, u⟩ h₁ ⟨⟨i', j'⟩, u'⟩ h₂ heq
    have hu := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2
    have hu' := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2
    have form (k l : Fin 4) (v : ℕ) : f ((k, l), v) = 1 + l.val + 4 * (k.val * M + v) := by
      unfold f
      ring
    rw [form, form] at heq
    have hj : j = j' := Fin.ext (by have := j.isLt; have := j'.isLt; omega)
    subst j'
    have he : i.val * M + u = i'.val * M + u' := by omega
    have hi : i = i' := by
      apply Fin.ext
      rcases lt_trichotomy i.val i'.val with hh | hh | hh
      · have h := Nat.mul_le_mul_right M (show i.val + 1 ≤ i'.val by omega)
        rw [Nat.add_mul, one_mul] at h
        omega
      · exact hh
      · have h := Nat.mul_le_mul_right M (show i'.val + 1 ≤ i.val by omega)
        rw [Nat.add_mul, one_mul] at h
        omega
    subst i'
    have h : u = u' := by omega
    subst u'
    rfl
  · intro x hx
    have lb := (Finset.mem_Icc.mp (hA hx)).1
    have ub := (Finset.mem_Icc.mp (hA hx)).2
    let y := x - 1
    let v := y % (4 * M)
    have hpos : 0 < 4 * M := by omega
    have hv : v < 4 * M := Nat.mod_lt _ hpos
    have hi : y / (4 * M) < 4 := (Nat.div_lt_iff_lt_mul hpos).mpr (by dsimp [y]; omega)
    have hj : v % 4 < 4 := Nat.mod_lt _ (by decide)
    have hu : v / 4 < M := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr (by omega)
    let p : (Fin 4 × Fin 4) × ℕ := ((⟨_, hi⟩, ⟨_, hj⟩), v / 4)
    have hfx : f p = x := by
      have h₁ := Nat.div_add_mod y (4 * M)
      have h₂ := Nat.div_add_mod v 4
      dsimp [f, p]
      rw [Nat.mul_comm (y / (4 * M)) (4 * M), Nat.mul_comm (v / 4) 4]
      change 1 + 4 * M * (y / (4 * M)) + v % 4 + 4 * (v / 4) = x
      change 4 * M * (y / (4 * M)) + v = y at h₁
      dsimp [y] at *
      omega
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by
      simp [p], Finset.mem_range.mpr hu⟩, hfx ▸ hx⟩, hfx⟩

private theorem cube_threshold {N a R K : ℕ} (hN : 0 < N) (h : a ^ 3 ≤ K * N * R ^ 2) :
    (a : ℝ) ≤ ((K : ℝ) + 1) * (N : ℝ) * ((R : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : 0 ≤ (R : ℝ) / (N : ℝ) := by positivity
  have hp : (((R : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 = ((R : ℝ) / (N : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    norm_num
  have hK : (K : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := by
    have hnK : (0 : ℝ) ≤ K := by positivity
    nlinarith [sq_nonneg (K : ℝ), pow_nonneg hnK 3]
  have hc : (a : ℝ) ^ 3 ≤ (((K : ℝ) + 1) * (N : ℝ) *
      ((R : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 := calc
    _ ≤ (K : ℝ) * (N : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast h
    _ ≤ ((K : ℝ) + 1) ^ 3 * (N : ℝ) * (R : ℝ) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, hp]; field_simp
  exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) hc

/-- Bound a dense block using four near-extremal residue sets and the mixed-residue constraints. -/
def H1 : Prop :=
  ∃ p K : ℕ, 2 ≤ p ∧ ∀ (M : ℕ) (B : Fin 4 → Finset ℕ), 0 < M →
    (∀ j, B j ⊆ range M ∧ (p - 1) * r 4 M ≤ p * (B j).card ∧
      ∀ u d, 0 < d → ¬ ∀ k < 4, u + k * d ∈ B j) →
    (∀ (j : Fin 4 → Fin 4) (u : Fin 4 → ℕ), j 0 ≠ j 1 →
      (∀ k, u k ∈ B (j k)) →
      ((j 0).val + 4 * u 0) + ((j 2).val + 4 * u 2) = 2 * ((j 1).val + 4 * u 1) →
      ((j 1).val + 4 * u 1) + ((j 3).val + 4 * u 3) = 2 * ((j 2).val + 4 * u 2) → False) →
    4 * M ≤ (∑ j, (B j).card) ^ 2 →
    (∑ j, (B j).card) ^ 3 ≤ K * (4 * M) * (r 3 (4 * M)) ^ 2

/-- A uniform lower bound for the three-term extremal number. -/
def H2 : Prop := ∀ N : ℕ, N ≤ 3 * (r 3 N) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3.H2 := by
  rintro ⟨p,K,hp,hrow⟩ hlower
  refine ⟨4,p,2 / 3,(16 * (K + 3) : ℕ) + 1, by decide, hp, by norm_num, by positivity, ?_⟩
  intro M A hM hA hf hlarge
  classical
  let B (i j : Fin 4) := (range M).filter (fun u => 1 + i.val * (4 * M) + j.val + u * 4 ∈ A)
  obtain ⟨T,hT,hTf,hTc⟩ := extremal_four M
  by_contra! absent
  have near (i j : Fin 4) : (p - 1) * r 4 M ≤ p * (B i j).card := by
    have h := absent i.val i.isLt j.val j.isLt T hT hTf
    simpa only [hTc] using h
  have cell_spec (i : Fin 4) (j : Fin 4) :
      B i j ⊆ range M ∧ (p - 1) * r 4 M ≤ p * (B i j).card ∧
        ∀ u d, 0 < d → ¬ ∀ k < 4, u + k * d ∈ B i j := by
    refine ⟨Finset.filter_subset _ _, near i j, ?_⟩
    intro u d hd hrun
    refine forbid_four hf (1 + i.val * (4 * M) + j.val + u * 4) (d * 4) (by omega) ?_
    intro k hk
    have mem := (Finset.mem_filter.mp (hrun k hk)).2
    change 1 + i.val * (4 * M) + j.val + (u + k * d) * 4 ∈ A at mem
    convert mem using 1
    ring
  have mixed (i : Fin 4) (j : Fin 4 → Fin 4) (u : Fin 4 → ℕ) (diff : j 0 ≠ j 1)
      (hm : ∀ k, u k ∈ B i (j k))
      (ha : ((j 0).val + 4 * u 0) + ((j 2).val + 4 * u 2) = 2 * ((j 1).val + 4 * u 1))
      (hb : ((j 1).val + 4 * u 1) + ((j 3).val + 4 * u 3) = 2 * ((j 2).val + 4 * u 2)) : False := by
    let x (k : Fin 4) := 1 + i.val * (4 * M) + (j k).val + u k * 4
    have hx (k : Fin 4) : x k ∈ A := (Finset.mem_filter.mp (hm k)).2
    have hne : x 0 ≠ x 1 := by
      intro he
      apply diff
      apply Fin.ext
      have := (j 0).isLt
      have := (j 1).isLt
      dsimp [x] at he
      omega
    exact forbid_midpoints hf (hx 0) (hx 1) (hx 2) (hx 3) hne (by dsimp [x]; omega) (by dsimp [x]; omega)
  let size (i : Fin 4) := ∑ j : Fin 4, (B i j).card
  have bound (i : Fin 4) : size i ^ 3 ≤ (K + 3) * (4 * M) * (r 3 (4 * M)) ^ 2 := by
    by_cases h : 4 * M ≤ size i ^ 2
    · exact (hrow M (B i) hM (cell_spec i) (mixed i) h).trans (by gcongr; omega)
    · have hsz : size i ≤ 4 * M := by
        by_contra! hh
        have hs : 1 ≤ size i := by omega
        have := Nat.mul_le_mul_left (size i) hs
        rw [← pow_two, mul_one] at this
        omega
      calc
        size i ^ 3 = size i ^ 2 * size i := by ring
        _ ≤ (3 * (r 3 (4 * M)) ^ 2) * (4 * M) :=
          Nat.mul_le_mul ((by omega : size i ^ 2 ≤ 4 * M).trans (hlower _)) hsz
        _ ≤ _ := by
          have hK : 3 ≤ K + 3 := by omega
          calc
            _ = 3 * (4 * M) * (r 3 (4 * M)) ^ 2 := by ring
            _ ≤ _ := by gcongr
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (univ : Finset (Fin 4)) size (by simp)
  have hsize : A.card ≤ 4 * size i := calc
    A.card = ∑ j : Fin 4, size j := (grid_partition hM hA).symm
    _ ≤ ∑ _j : Fin 4, size i := Finset.sum_le_sum hi
    _ = 4 * size i := by simp
  have hr : r 3 (4 * M) ≤ r 3 (4 * 4 * M) :=
    maxCard_monotone 3 (by omega : 4 * M ≤ 4 * 4 * M)
  have hc : A.card ^ 3 ≤ (16 * (K + 3)) * (4 * 4 * M) * (r 3 (4 * 4 * M)) ^ 2 := calc
    _ ≤ (4 * size i) ^ 3 := by gcongr
    _ = 64 * size i ^ 3 := by ring
    _ ≤ 64 * ((K + 3) * (4 * M) * (r 3 (4 * 4 * M)) ^ 2) := by
      apply Nat.mul_le_mul_left
      exact (bound i).trans (by gcongr)
    _ = _ := by ring
  exact (not_lt_of_ge (cube_threshold (by omega : 0 < 4 * 4 * M) hc)) hlarge

/-- The dense-block estimate is sufficient once the ternary bound is available. -/
theorem from_dense_blocks (h : H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3.H2 :=
  main h ternary_lower_bound

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2
