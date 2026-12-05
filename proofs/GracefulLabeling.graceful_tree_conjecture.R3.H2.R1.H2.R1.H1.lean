import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1
import Mathlib

/-!
# Spiders S(1^a, 2^b, 3^c) with b even and positive are graceful

Credit: @mht77

Write b = 2r+2. The spider S(1^(a+1), 2^(2r+1), 3^c) has m - 1 edges and the labeling `lab`
of R3.H2.R1.H1 (copied here) gives it a graceful labeling with the centre at 0 and its
(a+1)-th leaf at the top label m - 1. Read that leaf as the first two-leg of
S(1^a, 2^b, 3^c): the complement m - 1 - lab puts it at 0, and the new vertex at the end of
that leg gets m, which supplies the difference m. Positions after the new vertex shift by one,
which preserves the parent relation. The tree has m edges because it has m+1 vertices.
-/

namespace OMA.SpiderGracefulEven

/-- x is the parent of y in the breadth-first numbering of S(1^a, 2^b, 3^c). -/
def SpiderRel (a b c x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨ (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
    (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)

/-- The label of position p, for b = 2r+1. -/
def lab (a r c p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 4 * r + 2 + 3 * c + p
  else if p ≤ a + r then p - a
  else if p ≤ a + 2 * r + 1 then 2 * r + 1 + 3 * c + p - a
  else if p ≤ a + 2 * r + 1 + c then 2 * c + r + p - a
  else if p ≤ a + 3 * r + 1 + c then a + 5 * r + 3 * c + 3 - p
  else if p ≤ a + 4 * r + 2 + c then a + 5 * r + 2 * c + 3 - p
  else if p ≤ a + 4 * r + 2 + 2 * c then a + 6 * r + 3 * c + 4 - p
  else p - a - 3 * r - 2 - 2 * c

lemma lab_s1 (a r c p : ℕ) (h0 : p = 0) :
    lab a r c p = 0 := by
  rw [lab, if_pos (by omega)]

lemma lab_s2 (a r c p : ℕ) (h0 : 0 < p) (h1 : p ≤ a) :
    lab a r c p = 4 * r + 2 + 3 * c + p := by
  rw [lab, if_neg (by omega), if_pos (by omega)]

lemma lab_s3 (a r c p : ℕ) (h0 : a < p) (h1 : p ≤ a + r) :
    lab a r c p = p - a := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s4 (a r c p : ℕ) (h0 : a + r < p) (h1 : p ≤ a + 2 * r + 1) :
    lab a r c p = 2 * r + 1 + 3 * c + p - a := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s5 (a r c p : ℕ) (h0 : a + 2 * r + 1 < p) (h1 : p ≤ a + 2 * r + 1 + c) :
    lab a r c p = 2 * c + r + p - a := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]

lemma lab_s6 (a r c p : ℕ) (h0 : a + 2 * r + 1 + c < p) (h1 : p ≤ a + 3 * r + 1 + c) :
    lab a r c p = a + 5 * r + 3 * c + 3 - p := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]

lemma lab_s7 (a r c p : ℕ) (h0 : a + 3 * r + 1 + c < p) (h1 : p ≤ a + 4 * r + 2 + c) :
    lab a r c p = a + 5 * r + 2 * c + 3 - p := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s8 (a r c p : ℕ) (h0 : a + 4 * r + 2 + c < p) (h1 : p ≤ a + 4 * r + 2 + 2 * c) :
    lab a r c p = a + 6 * r + 3 * c + 4 - p := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s9 (a r c p : ℕ) (h0 : a + 4 * r + 2 + 2 * c < p) :
    lab a r c p = p - a - 3 * r - 2 - 2 * c := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The nine segments of `lab`. -/
lemma lab_cases (a r c p : ℕ) :
    (p = 0 ∧ lab a r c p = 0) ∨
    (0 < p ∧ p ≤ a ∧ lab a r c p = 4 * r + 2 + 3 * c + p) ∨
    (a < p ∧ p ≤ a + r ∧ lab a r c p = p - a) ∨
    (a + r < p ∧ p ≤ a + 2 * r + 1 ∧ lab a r c p = 2 * r + 1 + 3 * c + p - a) ∨
    (a + 2 * r + 1 < p ∧ p ≤ a + 2 * r + 1 + c ∧ lab a r c p = 2 * c + r + p - a) ∨
    (a + 2 * r + 1 + c < p ∧ p ≤ a + 3 * r + 1 + c ∧
      lab a r c p = a + 5 * r + 3 * c + 3 - p) ∨
    (a + 3 * r + 1 + c < p ∧ p ≤ a + 4 * r + 2 + c ∧
      lab a r c p = a + 5 * r + 2 * c + 3 - p) ∨
    (a + 4 * r + 2 + c < p ∧ p ≤ a + 4 * r + 2 + 2 * c ∧
      lab a r c p = a + 6 * r + 3 * c + 4 - p) ∨
    (a + 4 * r + 2 + 2 * c < p ∧ lab a r c p = p - a - 3 * r - 2 - 2 * c) := by
  by_cases g0 : p = 0
  · left
    exact ⟨by omega, lab_s1 a r c p (by omega)⟩
  by_cases g1 : p ≤ a
  · iterate 1 right
    left
    exact ⟨by omega, by omega, lab_s2 a r c p (by omega) (by omega)⟩
  by_cases g2 : p ≤ a + r
  · iterate 2 right
    left
    exact ⟨by omega, by omega, lab_s3 a r c p (by omega) (by omega)⟩
  by_cases g3 : p ≤ a + 2 * r + 1
  · iterate 3 right
    left
    exact ⟨by omega, by omega, lab_s4 a r c p (by omega) (by omega)⟩
  by_cases g4 : p ≤ a + 2 * r + 1 + c
  · iterate 4 right
    left
    exact ⟨by omega, by omega, lab_s5 a r c p (by omega) (by omega)⟩
  by_cases g5 : p ≤ a + 3 * r + 1 + c
  · iterate 5 right
    left
    exact ⟨by omega, by omega, lab_s6 a r c p (by omega) (by omega)⟩
  by_cases g6 : p ≤ a + 4 * r + 2 + c
  · iterate 6 right
    left
    exact ⟨by omega, by omega, lab_s7 a r c p (by omega) (by omega)⟩
  by_cases g7 : p ≤ a + 4 * r + 2 + 2 * c
  · iterate 7 right
    left
    exact ⟨by omega, by omega, lab_s8 a r c p (by omega) (by omega)⟩
  iterate 8 right
  exact ⟨by omega, lab_s9 a r c p (by omega)⟩

lemma lab_le (a r c p : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c) :
    lab a r c p ≤ a + 2 * (2 * r + 1) + 3 * c := by
  rcases lab_cases a r c p with h | h | h | h | h | h | h | h | h <;> omega

lemma lab_inj (a r c p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c)
    (hq : q ≤ a + 2 * (2 * r + 1) + 3 * c) (h : lab a r c p = lab a r c q) : p = q := by
  rcases lab_cases a r c p with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases lab_cases a r c q with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega

lemma lab_cover (a r c d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 2 * (2 * r + 1) + 3 * c) :
    ∃ x y, SpiderRel a (2 * r + 1) c x y ∧ Nat.dist (lab a r c x) (lab a r c y) = d := by
  unfold SpiderRel Nat.dist
  have h0 := lab_s1 a r c 0 rfl
  by_cases hA : d ≤ r
  · have e := lab_s3 a r c (a + d) (by omega) (by omega)
    exact ⟨0, a + d, by omega, by omega⟩
  by_cases hB : d ≤ r + 2 * c
  · rcases Nat.even_or_odd' (d - r) with ⟨j, hj | hj⟩
    · have e1 := lab_s8 a r c (a + 4 * r + 2 + c + (c + 1 - j)) (by omega) (by omega)
      have e2 := lab_s9 a r c (a + 4 * r + 2 + 2 * c + (c + 1 - j)) (by omega)
      exact ⟨a + 4 * r + 2 + c + (c + 1 - j), a + 4 * r + 2 + 2 * c + (c + 1 - j),
        by omega, by omega⟩
    · have e1 := lab_s5 a r c (a + 2 * r + 1 + (j + 1)) (by omega) (by omega)
      have e2 := lab_s8 a r c (a + 4 * r + 2 + c + (j + 1)) (by omega) (by omega)
      exact ⟨a + 2 * r + 1 + (j + 1), a + 4 * r + 2 + c + (j + 1), by omega, by omega⟩
  by_cases hC : d ≤ 2 * c + 3 * r + 1
  · rcases Nat.even_or_odd' (d - r) with ⟨j, hj | hj⟩
    · have e1 := lab_s3 a r c (a + (c + r + 1 - j)) (by omega) (by omega)
      have e2 := lab_s6 a r c (a + 2 * r + 1 + c + (c + r + 1 - j)) (by omega) (by omega)
      exact ⟨a + (c + r + 1 - j), a + 2 * r + 1 + c + (c + r + 1 - j), by omega, by omega⟩
    · have e1 := lab_s4 a r c (a + (r + j + 1 - c)) (by omega) (by omega)
      have e2 := lab_s7 a r c (a + 2 * r + 1 + c + (r + j + 1 - c)) (by omega) (by omega)
      exact ⟨a + (r + j + 1 - c), a + 2 * r + 1 + c + (r + j + 1 - c), by omega, by omega⟩
  by_cases hD : d ≤ 3 * r + 3 * c + 1
  · have e := lab_s5 a r c (a + d - 2 * c - r) (by omega) (by omega)
    exact ⟨0, a + d - 2 * c - r, by omega, by omega⟩
  by_cases hE : d ≤ 4 * r + 2 + 3 * c
  · have e := lab_s4 a r c (a + d - 2 * r - 1 - 3 * c) (by omega) (by omega)
    exact ⟨0, a + d - 2 * r - 1 - 3 * c, by omega, by omega⟩
  · have e := lab_s2 a r c (d - (4 * r + 2 + 3 * c)) (by omega) (by omega)
    exact ⟨0, d - (4 * r + 2 + 3 * c), by omega, by omega⟩

/-- Position of S(1^a, 2^(2r+2), 3^c) seen in S(1^(a+1), 2^(2r+1), 3^c). -/
def psi (a r c p : ℕ) : ℕ := if p ≤ a + (2 * r + 2) + c then p else p - 1

/-- Inverse of `psi` away from the new vertex. -/
def phi (a r c q : ℕ) : ℕ := if q ≤ a + (2 * r + 2) + c then q else q + 1

/-- The label of position p, for b = 2r+2. -/
def labE (a r c p : ℕ) : ℕ :=
  if p = a + (2 * r + 2) + c + 1 then a + 2 * (2 * r + 2) + 3 * c
  else a + 2 * (2 * r + 2) + 3 * c - 1 - lab (a + 1) r c (psi a r c p)

lemma psi_le (a r c p : ℕ) (hp : p ≤ a + 2 * (2 * r + 2) + 3 * c) :
    psi a r c p ≤ a + 1 + 2 * (2 * r + 1) + 3 * c := by
  unfold psi; split_ifs <;> omega

lemma labE_le (a r c p : ℕ) :
    labE a r c p ≤ a + 2 * (2 * r + 2) + 3 * c := by
  unfold labE; split_ifs <;> omega

lemma labE_inj (a r c p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 2) + 3 * c)
    (hq : q ≤ a + 2 * (2 * r + 2) + 3 * c) (h : labE a r c p = labE a r c q) : p = q := by
  have hp' := psi_le a r c p hp
  have hq' := psi_le a r c q hq
  have lp := lab_le (a + 1) r c _ hp'
  have lq := lab_le (a + 1) r c _ hq'
  unfold labE at h
  split_ifs at h with e1 e2 e2
  · omega
  · omega
  · omega
  · have e : lab (a + 1) r c (psi a r c p) = lab (a + 1) r c (psi a r c q) := by omega
    have := lab_inj (a + 1) r c _ _ hp' hq' e
    unfold psi at this
    split_ifs at this <;> omega

lemma labE_phi (a r c q : ℕ) (hq : q ≤ a + 1 + 2 * (2 * r + 1) + 3 * c) :
    labE a r c (phi a r c q) = a + 2 * (2 * r + 2) + 3 * c - 1 - lab (a + 1) r c q := by
  have hpsi : psi a r c (phi a r c q) = q := by
    unfold psi phi; split_ifs <;> omega
  have hne : phi a r c q ≠ a + (2 * r + 2) + c + 1 := by
    unfold phi; split_ifs <;> omega
  rw [labE, if_neg hne, hpsi]

lemma labE_cover (a r c d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 2 * (2 * r + 2) + 3 * c) :
    ∃ x y, SpiderRel a (2 * r + 2) c x y ∧ Nat.dist (labE a r c x) (labE a r c y) = d := by
  by_cases hm : d = a + 2 * (2 * r + 2) + 3 * c
  · have e1 : labE a r c (a + 1) = 0 := by
      have := lab_s2 (a + 1) r c (a + 1) (by omega) le_rfl
      rw [labE, if_neg (by omega), psi, if_pos (by omega), this]
      omega
    have e2 : labE a r c (a + (2 * r + 2) + c + 1) = a + 2 * (2 * r + 2) + 3 * c := by
      rw [labE, if_pos rfl]
    refine ⟨a + 1, a + (2 * r + 2) + c + 1, ?_, ?_⟩
    · unfold SpiderRel; omega
    · rw [e1, e2]; unfold Nat.dist; omega
  · obtain ⟨x, y, hxy, hd⟩ := lab_cover (a + 1) r c d h1 (by omega)
    have hx : x ≤ a + 1 + 2 * (2 * r + 1) + 3 * c := by unfold SpiderRel at hxy; omega
    have hy : y ≤ a + 1 + 2 * (2 * r + 1) + 3 * c := by unfold SpiderRel at hxy; omega
    have lx := lab_le (a + 1) r c x hx
    have ly := lab_le (a + 1) r c y hy
    refine ⟨phi a r c x, phi a r c y, ?_, ?_⟩
    · unfold SpiderRel at hxy ⊢
      unfold phi
      split_ifs <;> omega
    · rw [labE_phi a r c x hx, labE_phi a r c y hy]
      unfold Nat.dist at hd ⊢
      omega

/-- Positions form: for b even and positive and any a, c, there is a labeling of the positions
0..m, injective and bounded by m, whose parent-child differences cover 1..m. -/
theorem spider_positions (a b c : ℕ) (hb : Even b) (hb0 : 0 < b) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * b + 3 * c, L p ≤ a + 2 * b + 3 * c) ∧
      (∀ p ≤ a + 2 * b + 3 * c, ∀ q ≤ a + 2 * b + 3 * c, L p = L q → p = q) ∧
      ∀ d, 1 ≤ d → d ≤ a + 2 * b + 3 * c →
        ∃ x y, SpiderRel a b c x y ∧ Nat.dist (L x) (L y) = d := by
  obtain ⟨s, hs⟩ := hb
  obtain ⟨r, rfl⟩ : ∃ r, b = 2 * r + 2 := ⟨s - 1, by omega⟩
  exact ⟨labE a r c, fun p _ => labE_le a r c p,
    fun p hp q hq h => labE_inj a r c p q hp hq h, fun d h1 h2 => labE_cover a r c d h1 h2⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGracefulEven

open SimpleGraph OMA.SpiderGracefulEven in
theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1.H1 := by
  intro V _ _ T _ hT hclass
  obtain ⟨a, b, c, φ, ⟨hb, hb0⟩, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a b c (φ u) (φ v) ∨ SpiderRel a b c (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  intro m
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider_positions a b c hb hb0
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle u) _ (hle v) h),
    fun v => (hLle _ (hle v)).trans_eq hm.symm, ?_⟩
  intro d hd
  rw [Finset.mem_Icc] at hd
  obtain ⟨x, y, hxy, hd'⟩ := hcov d hd.1 (hd.2.trans_eq hm)
  have hx : x ≤ a + 2 * b + 3 * c := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 2 * b + 3 * c := by unfold SpiderRel at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
