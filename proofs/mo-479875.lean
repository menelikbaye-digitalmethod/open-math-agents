import OMAStatements.S_mo_479875

/-!
# Proof that `H^n_{cont}(ℝ, ℝ) = 0` for all `n ≥ 2`

For any continuous cocycle `c : (Fin (n + 2) → ℝ) → ℝ` (`coboundary c = 0`), we construct
an explicit continuous primitive `g = b₁ - Ψ : (Fin (n + 1) → ℝ) → ℝ` satisfying
`coboundary g = c`:
- `b₁ y := ∫ t in 0..1, c (Fin.cons t y)` satisfies `c₂ := c - coboundary b₁` given by
  `c₂ x = ∫ u in 0..(x 0), (c (Fin.cons (u + 1) (Fin.tail x)) - c (Fin.cons u (Fin.tail x)))`.
- Differentiating `s ↦ coboundary c₂ (Fin.cons s x) = 0` at `s = 0` via FTC-1 yields
  `c₂ = - coboundary Ψ`, where
  `Ψ y := ∫ v in 0..(y 0), (c (Fin.cons 1 (Fin.cons v (Fin.tail y))) - c (Fin.cons 0 (Fin.cons v (Fin.tail y))))`.
-/

namespace OMA.P_mo_479875

open OMA.S_mo_479875
open scoped Topology

private lemma continuous_cons_pair {k : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {g : α → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => (Fin.cons (f z) (g z) : Fin (k + 1) → ℝ)) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact hf
  | succ j => simp only [Fin.cons_succ]; exact (continuous_apply j).comp hg

private lemma continuous_cons {k : ℕ} :
    Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_cons_pair continuous_fst continuous_snd

private lemma continuous_tail {k : ℕ} :
    Continuous (fun x : Fin (k + 1) → ℝ => Fin.tail x) :=
  continuous_pi fun j => continuous_apply j.succ

private lemma continuous_face {k : ℕ} (i : Fin (k + 2)) :
    Continuous (fun x : Fin (k + 1) → ℝ => face i x) := by
  refine continuous_pi fun j => ?_
  unfold face
  split_ifs
  · exact continuous_apply j.succ
  · exact continuous_apply j.castSucc
  · exact continuous_apply j.castSucc
  · exact (continuous_apply j.castSucc).add (continuous_apply j.succ)
  · exact continuous_apply j.succ

private lemma neg_one_pow_succ_val (m : ℕ) : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by
  rw [pow_succ]; ring

private lemma neg_one_pow_succ_succ_val (m : ℕ) : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by
  rw [pow_add]; norm_num

private lemma coboundary_sub {k : ℕ} (f₁ f₂ : (Fin k → ℝ) → ℝ) :
    coboundary (fun y => f₁ y - f₂ y) = fun x => coboundary f₁ x - coboundary f₂ x := by
  ext x
  simp only [coboundary, mul_sub, Finset.sum_sub_distrib]

private lemma face_cons_zero {k : ℕ} (t : ℝ) (x : Fin (k + 1) → ℝ) :
    face 0 (Fin.cons t x) = x := by
  ext j
  simp [face]

private lemma face_cons_succ_zero {k : ℕ} (t : ℝ) (x : Fin (k + 1) → ℝ) :
    face (Fin.succ 0) (Fin.cons t x) = Fin.cons (t + x 0) (Fin.tail x) := by
  ext j
  refine Fin.cases ?_ (fun r => ?_) j
  · simp [face]
  · simp only [face, Fin.cons_succ, Fin.tail]
    have hne0 : ((Fin.succ 0 : Fin (k + 3)) : ℕ) ≠ 0 := by simp
    have hne1 : ((Fin.succ 0 : Fin (k + 3)) : ℕ) ≠ k + 2 := by simp
    have hlt : ¬ (r.succ : ℕ) + 1 < ((Fin.succ 0 : Fin (k + 3)) : ℕ) := by simp
    have hneq : (r.succ : ℕ) + 1 ≠ ((Fin.succ 0 : Fin (k + 3)) : ℕ) := by simp
    rw [if_neg hne0, if_neg hne1, if_neg hlt, if_neg hneq]

private lemma face_cons_succ_succ {k : ℕ} (j : Fin (k + 1)) (t : ℝ) (x : Fin (k + 1) → ℝ) :
    face j.succ.succ (Fin.cons t x) = Fin.cons t (face j.succ x) := by
  ext m
  refine Fin.cases ?_ (fun r => ?_) m
  · unfold face
    have hne0 : (j.succ.succ : ℕ) ≠ 0 := by simp
    rw [if_neg hne0]
    simp only [Fin.cons_zero, Fin.castSucc_zero]
    split_ifs
    · rfl
    · rfl
    · exfalso; simp only [Fin.val_succ, Fin.val_zero] at *; omega
    · exfalso; simp only [Fin.val_succ, Fin.val_zero] at *; omega
  · unfold face
    simp only [Fin.cons_succ, Fin.val_succ]
    have h1 : ¬ j.1 + 1 + 1 = 0 := by omega
    have h2 : ¬ j.1 + 1 = 0 := by omega
    rw [if_neg h1, if_neg h2]
    split_ifs <;> first | rfl | omega

private lemma tail_face_succ_succ {k : ℕ} (j : Fin (k + 1)) (x : Fin (k + 2) → ℝ) :
    Fin.cons ((face j.succ.succ x) 0) (Fin.tail (face j.succ.succ x)) = face j.succ.succ x :=
  Fin.cons_self_tail _

private lemma face_cons_tail_succ_succ {k : ℕ} (j : Fin (k + 1)) (v : ℝ) (x : Fin (k + 2) → ℝ) :
    Fin.cons v (Fin.tail (face j.succ.succ x)) = face j.succ.succ (Fin.cons v (Fin.tail x)) := by
  ext m
  refine Fin.cases ?_ (fun r => ?_) m
  · unfold face
    have hne0 : (j.succ.succ : ℕ) ≠ 0 := by simp
    rw [if_neg hne0]
    simp only [Fin.cons_zero, Fin.castSucc_zero]
    split_ifs
    · rfl
    · rfl
    · exfalso; simp only [Fin.val_succ, Fin.val_zero] at *; omega
    · exfalso; simp only [Fin.val_succ, Fin.val_zero] at *; omega
  · simp only [Fin.cons_succ, Fin.tail]
    unfold face
    simp only [Fin.val_succ]
    have h1 : ¬ j.1 + 1 + 1 = 0 := by omega
    rw [if_neg h1, if_neg h1]
    split_ifs with hlast hlt heq
    · rfl
    · simp only [Fin.cons_succ, Fin.castSucc_succ]
      rfl
    · simp only [Fin.cons_succ, Fin.castSucc_succ]
      rfl
    · simp only [Fin.cons_succ]
      rfl

private lemma face_apply_simp {k : ℕ} (i : Fin (k + 2)) (x : Fin (k + 1) → ℝ) (m : Fin k) :
    face i x m =
      if m.1 + 1 < i.1 then x m.castSucc
      else if m.1 + 1 = i.1 then x m.castSucc + x m.succ
      else x m.succ := by
  unfold face
  have hm : m.1 < k := m.isLt
  by_cases h0 : i.1 = 0
  · rw [if_pos h0, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h0]
    by_cases hlast : i.1 = k + 1
    · rw [if_pos hlast, if_pos (by omega)]
    · rw [if_neg hlast]

private lemma face_face_le {k : ℕ} (x : Fin (k + 2) → ℝ) (i j : Fin (k + 2)) (hij : j.1 ≤ i.1) :
    face i (face j.castSucc x) = face j (face i.succ x) := by
  ext m
  rw [face_apply_simp i, face_apply_simp j]
  rcases lt_trichotomy (m.1 + 1) i.1 with hmi | hmi | hmi
  · rw [if_pos hmi]
    rcases lt_trichotomy (m.1 + 1) j.1 with hmj | hmj | hmj
    · rw [if_pos hmj]
      simp only [face_apply_simp, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | rfl | (exfalso; omega)
    · rw [if_neg (by omega), if_pos hmj]
      simp only [face_apply_simp, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> try (exfalso; omega)
      exact congrArg₂ (· + ·) (congrArg x (Fin.ext rfl))
        (congrArg x (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ])))
    · rw [if_neg (by omega), if_neg (by omega)]
      simp only [face_apply_simp, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> try (exfalso; omega)
      exact congrArg x (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]))
  · rw [if_neg (by omega), if_pos hmi]
    rcases lt_trichotomy (m.1 + 1) j.1 with hmj | hmj | hmj
    · exfalso; omega
    · rw [if_neg (by omega), if_pos hmj]
      simp only [face_apply_simp, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> try (exfalso; omega)
      rw [add_assoc]
      exact congrArg₂ (· + ·) (congrArg x (Fin.ext rfl))
        (congrArg₂ (· + ·)
          (congrArg x (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ])))
          (congrArg x (Fin.ext rfl)))
    · rw [if_neg (by omega), if_neg (by omega)]
      simp only [face_apply_simp, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> try (exfalso; omega)
      exact congrArg₂ (· + ·)
        (congrArg x (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ])))
        (congrArg x (Fin.ext rfl))
  · rw [if_neg (by omega), if_neg (by omega)]
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [face_apply_simp, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | rfl | (exfalso; omega)

private lemma coboundary_coboundary {k : ℕ} (f : (Fin k → ℝ) → ℝ) :
    coboundary (coboundary f) = 0 := by
  ext x
  simp only [Pi.zero_apply, coboundary, Finset.mul_sum]
  rw [← Finset.sum_product']
  rw [Finset.univ_product_univ]
  let S₁ : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.1.1 ≤ p.2.1)
  let S₂ : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1)
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (le_or_gt _ _)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hbij : ∑ p ∈ S₂, (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * f (face p.2 (face p.1 x))) =
      ∑ p ∈ S₁, -((-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * f (face p.2 (face p.1 x)))) := by
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, ⟨p.1.1 - 1, by
        have hlt := (Finset.mem_filter.1 hp).2
        have : p.1.1 < k + 3 := p.1.isLt
        omega⟩))
      (fun p hp => by
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp; omega)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hlt1 := (Finset.mem_filter.1 hp₁).2
        have hlt2 := (Finset.mem_filter.1 hp₂).2
        have hf1 := congrArg Prod.fst heq
        have hf2 := congrArg (fun q => (q.2 : ℕ)) heq
        dsimp only at hf1 hf2
        have h2 : p₁.2 = p₂.2 := Fin.castSucc_injective _ hf1
        have h1 : p₁.1 = p₂.1 := Fin.ext (by omega)
        exact Prod.ext h1 h2)
      (fun q hq => by
        rw [Finset.mem_filter] at hq
        refine ⟨(q.2.succ, ⟨q.1.1, by have := hq.2; omega⟩), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp [hq.2]
        · rcases q with ⟨a, b⟩
          ext <;> simp)
      (fun p hp => by
        have hlt := (Finset.mem_filter.1 hp).2
        let i : Fin (k + 2) := ⟨p.1.1 - 1, by have := p.1.isLt; omega⟩
        have hi_succ : p.1 = i.succ := Fin.ext (by simp [i]; omega)
        have hi_val : (i : ℕ) + 1 = (p.1 : ℕ) := by simp [i]; omega
        have hle : p.2.1 ≤ i.1 := by simp [i]; omega
        have hface := face_face_le x i p.2 hle
        have hface' : face p.2 (face p.1 x) = face i (face p.2.castSucc x) :=
          calc
            face p.2 (face p.1 x) = face p.2 (face i.succ x) := by rw [hi_succ]
            _ = face i (face p.2.castSucc x) := hface.symm
        have hpow_eq : (-1 : ℝ) ^ (p.1 : ℕ) = -(-1 : ℝ) ^ ((p.1 : ℕ) - 1) := by
          rw [← hi_val, pow_succ]
          have : (i : ℕ) + 1 - 1 = (i : ℕ) := by omega
          rw [this]
          ring
        dsimp only
        rw [hface', hpow_eq]
        simp only [Fin.val_castSucc]
        ring)
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private lemma intervalIntegral_add_sub_shift {f : ℝ → ℝ} (hf : Continuous f) (x₀ : ℝ) :
    ∫ t in (0 : ℝ)..1, (f (t + x₀) - f t) = ∫ u in (0 : ℝ)..x₀, (f (u + 1) - f u) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable a b
  have hf_add : ∀ d : ℝ, Continuous (fun t => f (t + d)) := fun d => hf.comp (continuous_add_const d)
  rw [intervalIntegral.integral_sub ((hf_add x₀).intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_sub ((hf_add 1).intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_add_right f x₀, zero_add]
  rw [intervalIntegral.integral_comp_add_right f 1, zero_add, add_comm x₀ 1]
  have ha := intervalIntegral.integral_add_adjacent_intervals (hint 0 x₀) (hint x₀ (1 + x₀))
  have hb := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 (1 + x₀))
  linarith

private lemma primitive_exists {n : ℕ} (c : (Fin (n + 2) → ℝ) → ℝ) (hc_cont : Continuous c)
    (hc_cocycle : coboundary c = 0) :
    ∃ g : (Fin (n + 1) → ℝ) → ℝ, Continuous g ∧ coboundary g = c := by
  let b₁ : (Fin (n + 1) → ℝ) → ℝ := fun y => ∫ t in (0 : ℝ)..1, c (Fin.cons t y)
  have hb₁_cont : Continuous b₁ := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact hc_cont.comp (continuous_cons_pair continuous_snd continuous_fst)
  let c₂ : (Fin (n + 2) → ℝ) → ℝ := fun x => c x - coboundary b₁ x
  have hc₂_eq : ∀ x : Fin (n + 2) → ℝ,
      c₂ x = ∫ u in (0 : ℝ)..(x 0),
        (c (Fin.cons (u + 1) (Fin.tail x)) - c (Fin.cons u (Fin.tail x))) := by
    intro x
    have hcb₁ : coboundary b₁ x =
        ∫ t in (0 : ℝ)..1, ∑ i : Fin (n + 3), (-1 : ℝ) ^ (i : ℕ) * c (Fin.cons t (face i x)) := by
      unfold coboundary
      simp only [b₁, ← intervalIntegral.integral_const_mul]
      symm
      apply intervalIntegral.integral_finsetSum
      intro i _
      exact ((hc_cont.comp (continuous_cons_pair continuous_id continuous_const)).const_mul
        ((-1 : ℝ) ^ (i : ℕ))).intervalIntegrable 0 1
    have hintegrand : ∀ t : ℝ,
        ∑ i : Fin (n + 3), (-1 : ℝ) ^ (i : ℕ) * c (Fin.cons t (face i x)) =
          c x - (c (Fin.cons (t + x 0) (Fin.tail x)) - c (Fin.cons t (Fin.tail x))) := by
      intro t
      have h0 : coboundary c (Fin.cons t x) = 0 := congrFun hc_cocycle (Fin.cons t x)
      unfold coboundary at h0
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, face_cons_zero,
        face_cons_succ_zero] at h0 ⊢
      have hpow1 : (-1 : ℝ) ^ (0 + 1 : ℕ) = -1 := by norm_num
      rw [hpow1] at h0
      simp_rw [neg_one_pow_succ_succ_val] at h0
      simp_rw [neg_one_pow_succ_val]
      have htail : ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * c (face j.succ.succ (Fin.cons t x)) =
          ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * c (Fin.cons t (face j.succ x)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [face_cons_succ_succ]
      rw [htail] at h0
      have hsub_sum : ∑ j : Fin (n + 2), (-(-1 : ℝ) ^ (j : ℕ)) * c (Fin.cons t (face j.succ x)) =
          -∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * c (Fin.cons t (face j.succ x)) := by
        simp_rw [neg_mul, Finset.sum_neg_distrib]
      rw [hsub_sum]
      have hface0 : face 0 x = Fin.tail x := rfl
      rw [hface0]
      linarith
    rw [show c₂ x = c x - coboundary b₁ x from rfl, hcb₁]
    simp_rw [hintegrand]
    have hcont_diff : Continuous (fun t => c (Fin.cons t (Fin.tail x))) :=
      hc_cont.comp (continuous_cons_pair continuous_id continuous_const)
    have hshift : ∫ t in (0 : ℝ)..1,
        (c x - (c (Fin.cons (t + x 0) (Fin.tail x)) - c (Fin.cons t (Fin.tail x)))) =
        c x - ∫ t in (0 : ℝ)..1,
          (c (Fin.cons (t + x 0) (Fin.tail x)) - c (Fin.cons t (Fin.tail x))) := by
      have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        ((continuous_const : Continuous (fun _ : ℝ => c x)).intervalIntegrable 0 1)
        (((hcont_diff.comp (continuous_add_const (x 0))).sub hcont_diff).intervalIntegrable 0 1)
      simpa using hsub
    rw [hshift, sub_sub_cancel, intervalIntegral_add_sub_shift hcont_diff (x 0)]
  have hc₂_cocycle : coboundary c₂ = 0 := by
    have hsub : coboundary c₂ = fun x => coboundary c x - coboundary (coboundary b₁) x :=
      coboundary_sub c (coboundary b₁)
    rw [hsub, hc_cocycle, coboundary_coboundary]
    ext x
    simp
  let D : (Fin (n + 1) → ℝ) → ℝ := fun z => c (Fin.cons 1 z) - c (Fin.cons 0 z)
  have hD_cont : Continuous D :=
    (hc_cont.comp (continuous_cons_pair continuous_const continuous_id)).sub
      (hc_cont.comp (continuous_cons_pair continuous_const continuous_id))
  have hc₂_deriv : ∀ z : Fin (n + 1) → ℝ,
      HasDerivAt (fun s => c₂ (Fin.cons s z)) (D z) 0 := by
    intro z
    have hfun : (fun s => c₂ (Fin.cons s z)) =
        fun s => ∫ u in (0 : ℝ)..s, (c (Fin.cons (u + 1) z) - c (Fin.cons u z)) := by
      ext s
      rw [hc₂_eq (Fin.cons s z)]
      simp [Fin.tail_cons]
    rw [hfun]
    let f : ℝ → ℝ := fun u => c (Fin.cons (u + 1) z) - c (Fin.cons u z)
    have hf_cont : Continuous f :=
      (hc_cont.comp (continuous_cons_pair (continuous_id.add continuous_const) continuous_const)).sub
        (hc_cont.comp (continuous_cons_pair continuous_id continuous_const))
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 0)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hf_cont.continuousAt
    simpa [f, D] using hftc
  have hD_eq : ∀ x : Fin (n + 2) → ℝ,
      c (Fin.cons (x 0 + 1) (Fin.tail x)) - c (Fin.cons (x 0) (Fin.tail x)) =
        ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * D (face j.succ x) := by
    intro x
    have hzero : HasDerivAt (fun s => coboundary c₂ (Fin.cons s x)) (0 : ℝ) 0 := by
      have : (fun s => coboundary c₂ (Fin.cons s x)) = fun _ => 0 := by
        ext s
        exact congrFun hc₂_cocycle (Fin.cons s x)
      rw [this]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hsum_deriv : HasDerivAt (fun s => coboundary c₂ (Fin.cons s x))
        (0 - (c (Fin.cons (x 0 + 1) (Fin.tail x)) - c (Fin.cons (x 0) (Fin.tail x))) +
          ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * D (face j.succ x)) 0 := by
      have hfun : (fun s => coboundary c₂ (Fin.cons s x)) = fun s =>
          c₂ x - c₂ (Fin.cons (s + x 0) (Fin.tail x)) +
            ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * c₂ (Fin.cons s (face j.succ x)) := by
        ext s
        unfold coboundary
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, face_cons_zero,
          face_cons_succ_zero, neg_one_pow_succ_succ_val]
        simp only [zero_add, pow_one, neg_mul, one_mul]
        have htail : ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) *
              c₂ (face j.succ.succ (Fin.cons s x)) =
            ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * c₂ (Fin.cons s (face j.succ x)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [face_cons_succ_succ]
        rw [htail]
        ring
      rw [hfun]
      have hd1 : HasDerivAt (fun _ : ℝ => c₂ x) 0 0 := hasDerivAt_const (0 : ℝ) (c₂ x)
      have hd2 : HasDerivAt (fun s => c₂ (Fin.cons (s + x 0) (Fin.tail x)))
          (c (Fin.cons (x 0 + 1) (Fin.tail x)) - c (Fin.cons (x 0) (Fin.tail x))) 0 := by
        have hcomp : HasDerivAt (fun s => c₂ (Fin.cons (s + x 0) (Fin.tail x)))
            ((c (Fin.cons (0 + x 0 + 1) (Fin.tail x)) - c (Fin.cons (0 + x 0) (Fin.tail x))) * 1) 0 := by
          have hfun2 : (fun s => c₂ (Fin.cons (s + x 0) (Fin.tail x))) =
              fun s => ∫ u in (0 : ℝ)..(s + x 0),
                (c (Fin.cons (u + 1) (Fin.tail x)) - c (Fin.cons u (Fin.tail x))) := by
            ext s
            rw [hc₂_eq (Fin.cons (s + x 0) (Fin.tail x))]
            simp [Fin.tail_cons]
          rw [hfun2]
          let f : ℝ → ℝ := fun u => c (Fin.cons (u + 1) (Fin.tail x)) - c (Fin.cons u (Fin.tail x))
          have hf_cont : Continuous f :=
            (hc_cont.comp (continuous_cons_pair (continuous_id.add continuous_const) continuous_const)).sub
              (hc_cont.comp (continuous_cons_pair continuous_id continuous_const))
          have hftc := intervalIntegral.integral_hasDerivAt_right
            (hf_cont.intervalIntegrable 0 (0 + x 0))
            hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
            hf_cont.continuousAt
          exact hftc.comp 0 ((hasDerivAt_id 0).add_const (x 0))
        simpa using hcomp
      have hd3 : HasDerivAt
          (fun s => ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * c₂ (Fin.cons s (face j.succ x)))
          (∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * D (face j.succ x)) 0 := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        exact (hc₂_deriv (face j.succ x)).const_mul ((-1 : ℝ) ^ (j : ℕ))
      exact (hd1.sub hd2).add hd3
    have heq := hzero.unique hsum_deriv
    linarith
  let Ψ : (Fin (n + 1) → ℝ) → ℝ := fun y =>
    ∫ v in (0 : ℝ)..(y 0), D (Fin.cons v (Fin.tail y))
  have hΨ_cont : Continuous Ψ := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
      (continuous_apply 0)
    exact hD_cont.comp (continuous_cons_pair continuous_snd (continuous_tail.comp continuous_fst))
  have hcbΨ : ∀ x : Fin (n + 2) → ℝ, coboundary Ψ x = -c₂ x := by
    intro x
    unfold coboundary
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one, neg_mul,
      neg_one_pow_succ_succ_val]
    have h0_eq : face 0 x = Fin.tail x := rfl
    have h1_eq : (face (Fin.succ 0) x) 0 = x 0 + x 1 := by simp [face]
    have h1_tail : Fin.tail (face (Fin.succ 0) x) = Fin.tail (Fin.tail x) := by
      ext r
      unfold face
      have hne0 : ((Fin.succ 0 : Fin (n + 3)) : ℕ) ≠ 0 := by simp
      have hne1 : ((Fin.succ 0 : Fin (n + 3)) : ℕ) ≠ n + 2 := by simp
      have hlt : ¬ (r.succ : ℕ) + 1 < ((Fin.succ 0 : Fin (n + 3)) : ℕ) := by simp
      have hneq : (r.succ : ℕ) + 1 ≠ ((Fin.succ 0 : Fin (n + 3)) : ℕ) := by simp
      simp only [Fin.tail, hne0, ↓reduceIte, hne1, hlt, hneq]
    have hhead : Ψ (face 0 x) - Ψ (face (Fin.succ 0) x) =
        -∫ v in (0 : ℝ)..(x 0), D (face (Fin.succ 0) (Fin.cons v (Fin.tail x))) := by
      dsimp only [Ψ]
      have hfx1 : (Fin.tail x) 0 = x 1 := rfl
      rw [h0_eq, h1_eq, h1_tail, hfx1]
      have hint : ∀ a b : ℝ, IntervalIntegrable
          (fun v => D (Fin.cons v (Fin.tail (Fin.tail x)))) MeasureTheory.volume a b :=
        fun a b => (hD_cont.comp
          (continuous_cons_pair continuous_id continuous_const)).intervalIntegrable a b
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 (x 1))
        (hint (x 1) (x 0 + x 1))
      have hsub : (∫ v in (0 : ℝ)..(x 1), D (Fin.cons v (Fin.tail (Fin.tail x)))) -
          ∫ v in (0 : ℝ)..(x 0 + x 1), D (Fin.cons v (Fin.tail (Fin.tail x))) =
          -∫ v in (x 1)..(x 0 + x 1), D (Fin.cons v (Fin.tail (Fin.tail x))) := by linarith
      rw [hsub]
      congr 1
      symm
      calc
        ∫ v in (0 : ℝ)..(x 0), D (face (Fin.succ 0) (Fin.cons v (Fin.tail x)))
            = ∫ v in (0 : ℝ)..(x 0), D (Fin.cons (v + x 1) (Fin.tail (Fin.tail x))) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          rw [face_cons_succ_zero, hfx1]
        _ = ∫ v in (0 + x 1)..(x 0 + x 1), D (Fin.cons v (Fin.tail (Fin.tail x))) :=
          intervalIntegral.integral_comp_add_right
            (fun v => D (Fin.cons v (Fin.tail (Fin.tail x)))) (x 1)
        _ = ∫ v in (x 1)..(x 0 + x 1), D (Fin.cons v (Fin.tail (Fin.tail x))) := by
          rw [zero_add]
    have htail_sum :
        ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j : ℕ) * Ψ (face j.succ.succ x) =
          -∑ j : Fin (n + 1), (-1 : ℝ) ^ (j.succ : ℕ) *
            ∫ v in (0 : ℝ)..(x 0), D (face j.succ.succ (Fin.cons v (Fin.tail x))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : (face j.succ.succ x) 0 = x 0 := by
        unfold face
        have hne0 : (j.succ.succ : ℕ) ≠ 0 := by simp
        rw [if_neg hne0]
        split_ifs with hlast hlt heq
        · rfl
        · rfl
        · exfalso; simp only [Fin.val_zero, zero_add, Fin.val_succ] at heq; omega
        · exfalso; simp only [Fin.val_zero, zero_add, Fin.val_succ] at hlt heq; omega
      dsimp only [Ψ]
      rw [h0]
      simp_rw [face_cons_tail_succ_succ]
      simp only [Fin.val_succ, neg_one_pow_succ_val]
      ring
    rw [← add_assoc, ← sub_eq_add_neg, hhead, htail_sum]
    have hcomb :
        (-∫ v in (0 : ℝ)..(x 0), D (face (Fin.succ 0) (Fin.cons v (Fin.tail x)))) +
          (-∑ j : Fin (n + 1), (-1 : ℝ) ^ (j.succ : ℕ) *
            ∫ v in (0 : ℝ)..(x 0), D (face j.succ.succ (Fin.cons v (Fin.tail x)))) =
          -∫ v in (0 : ℝ)..(x 0),
            ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * D (face j.succ (Fin.cons v (Fin.tail x))) := by
      have hsum_int :
          ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j.succ : ℕ) *
            ∫ v in (0 : ℝ)..(x 0), D (face j.succ.succ (Fin.cons v (Fin.tail x))) =
            ∫ v in (0 : ℝ)..(x 0), ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j.succ : ℕ) *
              D (face j.succ.succ (Fin.cons v (Fin.tail x))) := by
        simp_rw [← intervalIntegral.integral_const_mul]
        symm
        apply intervalIntegral.integral_finsetSum
        intro j _
        exact ((hD_cont.comp ((continuous_face j.succ.succ).comp
          (continuous_cons_pair continuous_id continuous_const))).const_mul
          ((-1 : ℝ) ^ (j.succ : ℕ))).intervalIntegrable 0 (x 0)
      have hF₁ : Continuous (fun v => D (face (Fin.succ 0) (Fin.cons v (Fin.tail x)))) :=
        hD_cont.comp ((continuous_face (Fin.succ 0)).comp
          (continuous_cons_pair continuous_id continuous_const))
      have hF₂ : ∀ j : Fin (n + 1),
          Continuous (fun v => (-1 : ℝ) ^ (j.succ : ℕ) *
            D (face j.succ.succ (Fin.cons v (Fin.tail x)))) := fun j =>
        (hD_cont.comp ((continuous_face j.succ.succ).comp
          (continuous_cons_pair continuous_id continuous_const))).const_mul
          ((-1 : ℝ) ^ (j.succ : ℕ))
      have hadd_int := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (hF₁.intervalIntegrable 0 (x 0))
        (IntervalIntegrable.sum (Finset.univ : Finset (Fin (n + 1))) fun j _ =>
          (hF₂ j).intervalIntegrable 0 (x 0))
      simp only [Finset.sum_apply] at hadd_int
      rw [hsum_int, ← neg_add, ← hadd_int]
      congr 1
      refine intervalIntegral.integral_congr fun v _ => ?_
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul]
    rw [hcomb, hc₂_eq]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hD_v := (hD_eq (Fin.cons v (Fin.tail x))).symm
    simpa [Fin.tail_cons] using hD_v
  refine ⟨fun y => b₁ y - Ψ y, hb₁_cont.sub hΨ_cont, ?_⟩
  rw [coboundary_sub]
  ext x
  rw [hcbΨ x]
  dsimp only [c₂]
  ring

end OMA.P_mo_479875

theorem OMA.solution : type_of% @OMA.S_mo_479875.main := by
  intro n c hc_cont hc_cocycle
  exact OMA.P_mo_479875.primitive_exists c hc_cont hc_cocycle
