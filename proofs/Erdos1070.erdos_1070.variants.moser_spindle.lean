import FormalConjectures.ErdosProblems.«1070»

-- Problem: Erdős Problem 1070 — moser spindle
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1070.lean:100 (declaration Erdos1070.erdos_1070.variants.moser_spindle)
-- Credit: @ldy985 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.O2

open SimpleGraph Finset

/-- The Moser spindle: vertices 0 = O, 1 = P, 2, 3 = middle points of the first rhombus,
4 = P', 5, 6 = middle points of the rotated rhombus (rotation with cos = 5/6). -/
noncomputable def sx : Fin 7 → ℝ :=
  ![0, √3, √3 / 2, √3 / 2, 5 * √3 / 6, (5 * √3 - √11) / 12, (5 * √3 + √11) / 12]

noncomputable def sy : Fin 7 → ℝ :=
  ![0, 0, 1 / 2, -1 / 2, √3 * √11 / 6, (√3 * √11 + 5) / 12, (√3 * √11 - 5) / 12]

def edges : List (ℕ × ℕ) :=
  [(0, 2), (0, 3), (2, 3), (1, 2), (1, 3), (0, 5), (0, 6), (5, 6), (4, 5), (4, 6), (1, 4)]

def E (a b : Fin 7) : Bool :=
  edges.contains (a.val, b.val) || edges.contains (b.val, a.val)

theorem il : ∀ S : Finset (Fin 7), (∀ a ∈ S, ∀ b ∈ S, E a b = false) → S.card ≤ 2 := by
  decide +kernel

theorem Ei : ∀ a : Fin 7, E a a = false := by decide

noncomputable def pt (i : ℕ) (j : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sx j + 10 * (i : ℝ), sy j]

theorem pt0 (i : ℕ) (j : Fin 7) : pt i j 0 = sx j + 10 * (i : ℝ) := by simp [pt]

theorem pt1 (i : ℕ) (j : Fin 7) : pt i j 1 = sy j := by simp [pt]

theorem dp (i : ℕ) (a b : Fin 7) :
    dist (pt i a) (pt i b) = √((sx a - sx b) ^ 2 + (sy a - sy b) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt0, pt0, pt1, pt1, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]
  congr 1
  ring

theorem K : √3 ^ 2 = 3 ∧ √11 ^ 2 = 11 ∧ √3 < 1.74 ∧ 1.73 < √3 ∧ √11 < 3.32 ∧ 3.31 < √11 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have p3 := Real.sqrt_nonneg 3
  have p11 := Real.sqrt_nonneg 11
  refine ⟨h3, h11, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem es (a b : Fin 7) (h : E a b = true) :
    (sx a - sx b) ^ 2 + (sy a - sy b) ^ 2 = 1 := by
  obtain ⟨h3, h11, -⟩ := K
  have h33 : √3 ^ 2 * √11 ^ 2 = 33 := by rw [h3, h11]; norm_num
  fin_cases a <;> fin_cases b <;>
    first
    | (exfalso; revert h; decide)
    | (norm_num [sx, sy]; done)
    | (simp [sx, sy] <;> ring_nf <;> nlinarith [h3, h11, h33])

theorem sb (j : Fin 7) : 0 ≤ sx j ∧ sx j ≤ 2 := by
  obtain ⟨-, -, a1, a2, b1, b2⟩ := K
  fin_cases j <;> constructor <;> simp [sx] <;> linarith

theorem si (a b : Fin 7) (hx : sx a = sx b) (hy : sy a = sy b) : a = b := by
  obtain ⟨-, -, a1, a2, b1, b2⟩ := K
  fin_cases a <;> fin_cases b <;> simp [sx, sy] at hx hy ⊢ <;> linarith

theorem pj {i i' : ℕ} {a b : Fin 7} (h : pt i a = pt i' b) : i = i' ∧ a = b := by
  have h0 : sx a + 10 * (i : ℝ) = sx b + 10 * (i' : ℝ) := by rw [← pt0, ← pt0, h]
  have h1 : sy a = sy b := by rw [← pt1 i a, ← pt1 i' b, h]
  have ba := sb a
  have bb := sb b
  obtain rfl : i = i' := by
    have h2 : (i : ℝ) < i' + 1 := by linarith
    have h3 : (i' : ℝ) < i + 1 := by linarith
    have : i < i' + 1 := by exact_mod_cast h2
    have : i' < i + 1 := by exact_mod_cast h3
    omega
  exact ⟨rfl, si a b (by linarith) h1⟩

theorem mn (m : ℕ) : Erdos1070.f (7 * m) ≤ 2 * m := by
  classical
  let φ : Fin m × Fin 7 → EuclideanSpace ℝ (Fin 2) := fun ij => pt ij.1 ij.2
  have hφ : Function.Injective φ := by
    rintro ⟨i, a⟩ ⟨i', b⟩ h
    obtain ⟨h1, h2⟩ := pj h
    simp only [Prod.mk.injEq]
    exact ⟨Fin.ext h1, h2⟩
  set X : Finset (EuclideanSpace ℝ (Fin 2)) := univ.image φ
  have hf := Erdos1070.f_le X
  rw [show X.card = 7 * m by rw [card_image_of_injective _ hφ]; simp [mul_comm]] at hf
  refine hf.trans ?_
  obtain ⟨s, hs⟩ :=
    (UnitDistancePlaneGraph (X : Set (EuclideanSpace ℝ (Fin 2)))).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  let sv : Finset (EuclideanSpace ℝ (Fin 2)) := s.image Subtype.val
  let T : Finset (Fin m × Fin 7) := univ.filter fun ij => φ ij ∈ sv
  have hfib (i : Fin m) : (T.filter fun ij => ij.1 = i).card ≤ 2 := by
    let S : Finset (Fin 7) := univ.filter fun j => (i, j) ∈ T
    refine (card_le_card_of_injOn Prod.snd ?_ fun x hx y hy hxy => Prod.ext
      ((mem_filter.1 (mem_coe.1 hx)).2.trans (mem_filter.1 (mem_coe.1 hy)).2.symm) hxy).trans
      (il S fun a ha b hb => ?_)
    · rintro ⟨i', j⟩ hij
      obtain ⟨h1, rfl⟩ := mem_filter.1 (mem_coe.1 hij)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1⟩)
    by_contra hE
    have hE' : E a b = true := by simpa using hE
    have hab : a ≠ b := by rintro rfl; simp [Ei] at hE'
    obtain ⟨va, hva, hva'⟩ := mem_image.1 (mem_filter.1 (mem_filter.1 ha).2).2
    obtain ⟨vb, hvb, hvb'⟩ := mem_image.1 (mem_filter.1 (mem_filter.1 hb).2).2
    refine hs.isIndepSet hva hvb (fun h => hab (Prod.mk.inj (hφ (hva'.symm.trans
      ((congrArg Subtype.val h).trans hvb')))).2) ?_
    show dist (va : EuclideanSpace ℝ (Fin 2)) vb = 1
    rw [hva', hvb']
    exact (dp _ a b).trans (by rw [es a b hE', Real.sqrt_one])
  calc s.card = sv.card := (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (T.image φ).card := card_le_card fun x hx => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 hx
      obtain ⟨ij, -, hij⟩ := mem_image.1 (mem_coe.1 v.2)
      exact mem_image.2 ⟨ij, mem_filter.2 ⟨mem_univ _, hij ▸ hx⟩, hij⟩
    _ ≤ T.card := card_image_le
    _ = ∑ i : Fin m, (T.filter fun ij => ij.1 = i).card :=
        card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ x.1)
    _ ≤ ∑ _i : Fin m, 2 := sum_le_sum fun i _ => hfib i
    _ = 2 * m := by simp [mul_comm]

end OMA.O2

theorem OMA.solution : type_of% @Erdos1070.erdos_1070.variants.moser_spindle := by
  exact OMA.O2.mn
