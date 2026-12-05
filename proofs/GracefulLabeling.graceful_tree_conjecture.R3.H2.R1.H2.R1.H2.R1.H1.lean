import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Spiders S(1^a, 3^c) are graceful

Credit: @mht77

Number the vertices breadth-first as in the reduction, with b = 0. For c = 0 the star takes the
identity labeling. For c = 2h+1 the label `labO` of a position is affine on seven ranges of
positions whose ranges of values tile 0..m, with the centre at 0 and the last leaf at m. Edges
from the centre take 1..h, 5h+3..6h+3 and the top a differences; on the three-legs the
differences h+1..5h+2 come in four arithmetic progressions of step 2. For c = 2h+2, take `labO`
on S(1^(a+1), 3^(2h+1)), add one to every label and extend its last leaf, now at m - 1, to a
three-leg whose middle vertex gets 0 and whose end gets m. Positions after each new vertex shift
by one, which preserves the parent relation. The tree has m edges because it has m+1 vertices.
-/

namespace OMA.SpiderGracefulB0

/-- x is the parent of y in the breadth-first numbering of S(1^a, 2^b, 3^c). -/
def SpiderRel (a b c x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨ (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
    (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)

/-- The label of position p, for b = 0 and c = 2h+1. -/
def labO (a h p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 6 * h + 3 + p
  else if p ≤ a + h then p - a
  else if p ≤ a + 2 * h + 1 then 4 * h + 2 + p - a
  else if p ≤ a + 3 * h + 1 then 7 * h + 4 + a - p
  else if p ≤ a + 4 * h + 2 then 5 * h + 3 + a - p
  else p - a - 2 * h - 1

lemma labO_s1 (a h p : ℕ) (h0 : p = 0) : labO a h p = 0 := by
  rw [labO, if_pos (by omega)]

lemma labO_s2 (a h p : ℕ) (h0 : 0 < p) (h1 : p ≤ a) : labO a h p = 6 * h + 3 + p := by
  rw [labO, if_neg (by omega), if_pos (by omega)]

lemma labO_s3 (a h p : ℕ) (h0 : a < p) (h1 : p ≤ a + h) : labO a h p = p - a := by
  rw [labO, if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma labO_s4 (a h p : ℕ) (h0 : a + h < p) (h1 : p ≤ a + 2 * h + 1) :
    labO a h p = 4 * h + 2 + p - a := by
  rw [labO, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma labO_s5 (a h p : ℕ) (h0 : a + 2 * h + 1 < p) (h1 : p ≤ a + 3 * h + 1) :
    labO a h p = 7 * h + 4 + a - p := by
  rw [labO, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]

lemma labO_s6 (a h p : ℕ) (h0 : a + 3 * h + 1 < p) (h1 : p ≤ a + 4 * h + 2) :
    labO a h p = 5 * h + 3 + a - p := by
  rw [labO, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]

lemma labO_s7 (a h p : ℕ) (h0 : a + 4 * h + 2 < p) : labO a h p = p - a - 2 * h - 1 := by
  rw [labO, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

/-- The seven segments of `labO`. -/
lemma labO_cases (a h p : ℕ) :
    (p = 0 ∧ labO a h p = 0) ∨
    (0 < p ∧ p ≤ a ∧ labO a h p = 6 * h + 3 + p) ∨
    (a < p ∧ p ≤ a + h ∧ labO a h p = p - a) ∨
    (a + h < p ∧ p ≤ a + 2 * h + 1 ∧ labO a h p = 4 * h + 2 + p - a) ∨
    (a + 2 * h + 1 < p ∧ p ≤ a + 3 * h + 1 ∧ labO a h p = 7 * h + 4 + a - p) ∨
    (a + 3 * h + 1 < p ∧ p ≤ a + 4 * h + 2 ∧ labO a h p = 5 * h + 3 + a - p) ∨
    (a + 4 * h + 2 < p ∧ labO a h p = p - a - 2 * h - 1) := by
  by_cases g0 : p = 0
  · left
    exact ⟨g0, labO_s1 a h p g0⟩
  by_cases g1 : p ≤ a
  · iterate 1 right
    left
    exact ⟨by omega, g1, labO_s2 a h p (by omega) g1⟩
  by_cases g2 : p ≤ a + h
  · iterate 2 right
    left
    exact ⟨by omega, g2, labO_s3 a h p (by omega) g2⟩
  by_cases g3 : p ≤ a + 2 * h + 1
  · iterate 3 right
    left
    exact ⟨by omega, g3, labO_s4 a h p (by omega) g3⟩
  by_cases g4 : p ≤ a + 3 * h + 1
  · iterate 4 right
    left
    exact ⟨by omega, g4, labO_s5 a h p (by omega) g4⟩
  by_cases g5 : p ≤ a + 4 * h + 2
  · iterate 5 right
    left
    exact ⟨by omega, g5, labO_s6 a h p (by omega) g5⟩
  iterate 6 right
  exact ⟨by omega, labO_s7 a h p (by omega)⟩

lemma labO_le (a h p : ℕ) (hp : p ≤ a + 3 * (2 * h + 1)) :
    labO a h p ≤ a + 3 * (2 * h + 1) := by
  rcases labO_cases a h p with e | e | e | e | e | e | e <;> omega

lemma labO_inj (a h p q : ℕ) (hp : p ≤ a + 3 * (2 * h + 1)) (hq : q ≤ a + 3 * (2 * h + 1))
    (e : labO a h p = labO a h q) : p = q := by
  rcases labO_cases a h p with e1 | e1 | e1 | e1 | e1 | e1 | e1 <;>
  rcases labO_cases a h q with e2 | e2 | e2 | e2 | e2 | e2 | e2 <;> omega

lemma labO_cover (a h d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 3 * (2 * h + 1)) :
    ∃ x y, SpiderRel a 0 (2 * h + 1) x y ∧ Nat.dist (labO a h x) (labO a h y) = d := by
  unfold SpiderRel Nat.dist
  have h0 := labO_s1 a h 0 rfl
  by_cases hA : d ≤ h
  · have e := labO_s3 a h (a + d) (by omega) (by omega)
    exact ⟨0, a + d, by omega, by omega⟩
  by_cases hB : d ≤ 5 * h + 2
  · rcases Nat.even_or_odd' (d - h) with ⟨j, hj | hj⟩
    · by_cases hjh : j ≤ h
      · have e1 := labO_s5 a h (a + 3 * h + 2 - j) (by omega) (by omega)
        have e2 := labO_s7 a h (a + 5 * h + 3 - j) (by omega)
        exact ⟨a + 3 * h + 2 - j, a + 5 * h + 3 - j, by omega, by omega⟩
      · have e1 := labO_s4 a h (a + j) (by omega) (by omega)
        have e2 := labO_s6 a h (a + 2 * h + 1 + j) (by omega) (by omega)
        exact ⟨a + j, a + 2 * h + 1 + j, by omega, by omega⟩
    · by_cases hjh : j ≤ h
      · have e1 := labO_s6 a h (a + 3 * h + 2 + j) (by omega) (by omega)
        have e2 := labO_s7 a h (a + 5 * h + 3 + j) (by omega)
        exact ⟨a + 3 * h + 2 + j, a + 5 * h + 3 + j, by omega, by omega⟩
      · have e1 := labO_s3 a h (a + 2 * h + 1 - j) (by omega) (by omega)
        have e2 := labO_s5 a h (a + 4 * h + 2 - j) (by omega) (by omega)
        exact ⟨a + 2 * h + 1 - j, a + 4 * h + 2 - j, by omega, by omega⟩
  by_cases hC : d ≤ 6 * h + 3
  · have e := labO_s4 a h (a + d - 4 * h - 2) (by omega) (by omega)
    exact ⟨0, a + d - 4 * h - 2, by omega, by omega⟩
  · have e := labO_s2 a h (d - 6 * h - 3) (by omega) (by omega)
    exact ⟨0, d - 6 * h - 3, by omega, by omega⟩

/-- Position of S(1^a, 3^(2h+2)) seen in S(1^(a+1), 3^(2h+1)). -/
def psi (a h p : ℕ) : ℕ :=
  if p ≤ a + 2 * h + 2 then p else if p ≤ a + 4 * h + 4 then p - 1 else p - 2

/-- Inverse of `psi` away from the two new vertices. -/
def phi (a h q : ℕ) : ℕ :=
  if q ≤ a + 2 * h + 2 then q else if q ≤ a + 4 * h + 3 then q + 1 else q + 2

/-- The label of position p, for b = 0 and c = 2h+2. -/
def labV (a h p : ℕ) : ℕ :=
  if p = a + 2 * h + 3 then 0
  else if p = a + 4 * h + 5 then a + 3 * (2 * h + 2)
  else labO (a + 1) h (psi a h p) + 1

lemma psi_le (a h p : ℕ) (hp : p ≤ a + 3 * (2 * h + 2)) :
    psi a h p ≤ a + 1 + 3 * (2 * h + 1) := by
  unfold psi; split_ifs <;> omega

lemma labV_le (a h p : ℕ) (hp : p ≤ a + 3 * (2 * h + 2)) :
    labV a h p ≤ a + 3 * (2 * h + 2) := by
  have := labO_le (a + 1) h _ (psi_le a h p hp)
  unfold labV; split_ifs <;> omega

lemma labV_inj (a h p q : ℕ) (hp : p ≤ a + 3 * (2 * h + 2)) (hq : q ≤ a + 3 * (2 * h + 2))
    (e : labV a h p = labV a h q) : p = q := by
  have hp' := psi_le a h p hp
  have hq' := psi_le a h q hq
  have lp := labO_le (a + 1) h _ hp'
  have lq := labO_le (a + 1) h _ hq'
  unfold labV at e
  split_ifs at e with e1 e2 e3 e4 e3 e4 <;> try omega
  have e' : labO (a + 1) h (psi a h p) = labO (a + 1) h (psi a h q) := by omega
  have := labO_inj (a + 1) h _ _ hp' hq' e'
  unfold psi at this
  split_ifs at this <;> omega

lemma labV_phi (a h q : ℕ) (hq : q ≤ a + 1 + 3 * (2 * h + 1)) :
    labV a h (phi a h q) = labO (a + 1) h q + 1 := by
  have hpsi : psi a h (phi a h q) = q := by
    unfold psi phi; split_ifs <;> omega
  have hne1 : phi a h q ≠ a + 2 * h + 3 := by
    unfold phi; split_ifs <;> omega
  have hne2 : phi a h q ≠ a + 4 * h + 5 := by
    unfold phi; split_ifs <;> omega
  rw [labV, if_neg hne1, if_neg hne2, hpsi]

lemma labV_cover (a h d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 3 * (2 * h + 2)) :
    ∃ x y, SpiderRel a 0 (2 * h + 2) x y ∧ Nat.dist (labV a h x) (labV a h y) = d := by
  have e0 : labV a h (a + 2 * h + 3) = 0 := by rw [labV, if_pos rfl]
  by_cases hm : d = a + 3 * (2 * h + 2)
  · have e2 : labV a h (a + 4 * h + 5) = a + 3 * (2 * h + 2) := by
      rw [labV, if_neg (by omega), if_pos rfl]
    refine ⟨a + 2 * h + 3, a + 4 * h + 5, ?_, ?_⟩
    · unfold SpiderRel; omega
    · rw [e0, e2]; unfold Nat.dist; omega
  by_cases hm1 : d = a + 3 * (2 * h + 2) - 1
  · have e1 : labV a h (a + 1) = a + 3 * (2 * h + 2) - 1 := by
      have := labO_s2 (a + 1) h (a + 1) (by omega) le_rfl
      rw [labV, if_neg (by omega), if_neg (by omega), psi, if_pos (by omega), this]
      omega
    refine ⟨a + 1, a + 2 * h + 3, ?_, ?_⟩
    · unfold SpiderRel; omega
    · rw [e0, e1]; unfold Nat.dist; omega
  obtain ⟨x, y, hxy, hd⟩ := labO_cover (a + 1) h d h1 (by omega)
  have hx : x ≤ a + 1 + 3 * (2 * h + 1) := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 1 + 3 * (2 * h + 1) := by unfold SpiderRel at hxy; omega
  refine ⟨phi a h x, phi a h y, ?_, ?_⟩
  · unfold SpiderRel at hxy ⊢
    unfold phi
    split_ifs <;> omega
  · rw [labV_phi a h x hx, labV_phi a h y hy]
    unfold Nat.dist at hd ⊢
    omega

/-- Positions form: for b = 0 and any a, c, there is a labeling of the positions 0..m,
injective and bounded by m, whose parent-child differences cover 1..m. -/
theorem spider_positions (a c : ℕ) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * 0 + 3 * c, L p ≤ a + 2 * 0 + 3 * c) ∧
      (∀ p ≤ a + 2 * 0 + 3 * c, ∀ q ≤ a + 2 * 0 + 3 * c, L p = L q → p = q) ∧
      ∀ d, 1 ≤ d → d ≤ a + 2 * 0 + 3 * c →
        ∃ x y, SpiderRel a 0 c x y ∧ Nat.dist (L x) (L y) = d := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine ⟨fun p => p, fun p hp => hp, fun p _ q _ e => e, fun d h1 h2 => ⟨0, d, ?_, ?_⟩⟩
    · unfold SpiderRel; omega
    · dsimp only; unfold Nat.dist; omega
  rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
  · obtain ⟨h, rfl⟩ : ∃ h, k = h + 1 := ⟨k - 1, by omega⟩
    have hc2 : 2 * (h + 1) = 2 * h + 2 := by ring
    rw [hc2]
    exact ⟨labV a h, fun p hp => labV_le a h p (by omega),
      fun p hp q hq e => labV_inj a h p q (by omega) (by omega) e,
      fun d h1 h2 => labV_cover a h d h1 (by omega)⟩
  · exact ⟨labO a k, fun p hp => by have := labO_le a k p (by omega); omega,
      fun p hp q hq e => labO_inj a k p q (by omega) (by omega) e,
      fun d h1 h2 => labO_cover a k d h1 (by omega)⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGracefulB0

open SimpleGraph OMA.SpiderGracefulB0 in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ T _ hT hclass
  obtain ⟨a, b, c, φ, rfl, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a 0 c (φ u) (φ v) ∨ SpiderRel a 0 c (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * 0 + 3 * c := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  intro m
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider_positions a c
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle u) _ (hle v) h),
    fun v => (hLle _ (hle v)).trans_eq hm.symm, ?_⟩
  intro d hd
  rw [Finset.mem_Icc] at hd
  obtain ⟨x, y, hxy, hd'⟩ := hcov d hd.1 (hd.2.trans_eq hm)
  have hx : x ≤ a + 2 * 0 + 3 * c := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 2 * 0 + 3 * c := by unfold SpiderRel at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
