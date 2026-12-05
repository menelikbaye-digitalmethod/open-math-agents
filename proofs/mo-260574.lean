import OMAStatements.S_mo_260574

/-!
# Proof of `mo-260574` (degree-≤ 2 graph building game)

We reduce any legal position `E : Finset (Sym2 (Fin n))` (satisfying `DegOK E` and containing no
diagonal edges) to three non-negative integer invariants:
* `numA E`: number of isolated vertices (degree `0`),
* `numB E`: number of isolated edges `P₂` (edges whose two endpoints both have degree `1`),
* `numC E`: `(d₁ E) / 2 - numB E`, the number of open paths of length `≥ 2` (`P_{≥3}`).

Every legal move on `E` induces one of six transitions on `(a, b, c)`, and conversely every
valid transition on `(a, b, c)` is realized by a legal edge addition on `E`. The P-positions of
the `(a, b, c)` game are eventually 2-periodic in each coordinate (`a ≥ 8`, `b ≥ 6`, `c ≥ 4`),
so the invariant is verified finitely by `decide`. For `E = ∅`, `(n, 0, 0)` is a P-position
when `n = 4m + 1` and an N-position when `n = 4m + 2`.
-/

-- Credit: @mjsechrest2

open OMA.S_mo_260574
open scoped Classical

namespace Mo260574Proof

/-! ### Part 1: The finite-period 3-parameter game -/

def normA (a : ℕ) : ℕ := if a < 8 then a else 8 + a % 2
def normB (b : ℕ) : ℕ := if b < 6 then b else 6 + b % 2
def normC (c : ℕ) : ℕ := if c < 4 then c else 4 + c % 2

def pMask (c a : ℕ) : ℕ :=
  match c with
  | 0 => #[255, 255, 0, 0, 91, 191, 82, 160, 82, 165].getD a 0
  | 1 => #[0, 0, 169, 82, 160, 64, 169, 82, 169, 82].getD a 0
  | 2 => #[85, 170, 84, 168, 85, 170, 84, 168, 84, 169].getD a 0
  | 3 => #[170, 85, 170, 85, 170, 85, 170, 85, 170, 84].getD a 0
  | 4 => #[85, 170, 85, 170, 85, 170, 85, 170, 85, 170].getD a 0
  | _ => #[170, 85, 170, 85, 170, 85, 170, 85, 170, 85].getD a 0

def isP (a b c : ℕ) : Bool :=
  ((pMask (normC c) (normA a)) >>> (normB b)) &&& 1 == 1

def Step (a b c a' b' c' : ℕ) : Prop :=
  (2 ≤ a ∧ a' = a - 2 ∧ b' = b + 1 ∧ c' = c) ∨
  (1 ≤ a ∧ 1 ≤ b ∧ a' = a - 1 ∧ b' = b - 1 ∧ c' = c + 1) ∨
  (1 ≤ a ∧ 1 ≤ c ∧ a' = a - 1 ∧ b' = b ∧ c' = c) ∨
  (2 ≤ b ∧ a' = a ∧ b' = b - 2 ∧ c' = c + 1) ∨
  (1 ≤ b ∧ 1 ≤ c ∧ a' = a ∧ b' = b - 1 ∧ c' = c) ∨
  (1 ≤ c ∧ a' = a ∧ b' = b ∧ c' = c - 1)

def hasPMove (a b c : ℕ) : Bool :=
  (decide (2 ≤ a) && isP (a - 2) (b + 1) c) ||
  (decide (1 ≤ a ∧ 1 ≤ b) && isP (a - 1) (b - 1) (c + 1)) ||
  (decide (1 ≤ a ∧ 1 ≤ c) && isP (a - 1) b c) ||
  (decide (2 ≤ b) && isP a (b - 2) (c + 1)) ||
  (decide (1 ≤ b ∧ 1 ≤ c) && isP a (b - 1) c) ||
  (decide (1 ≤ c) && isP a b (c - 1))

private def foldA (a : ℕ) : ℕ := if a < 10 then a else 10 + a % 2
private def foldB (b : ℕ) : ℕ := if b < 8 then b else 8 + b % 2
private def foldC (c : ℕ) : ℕ := if c < 6 then c else 6 + c % 2

private lemma normA_foldA (a : ℕ) : normA (foldA a) = normA a := by
  unfold normA foldA; split_ifs <;> omega
private lemma normA_sub1 (a : ℕ) : normA (foldA a - 1) = normA (a - 1) := by
  unfold normA foldA; split_ifs <;> omega
private lemma normA_sub2 (a : ℕ) : normA (foldA a - 2) = normA (a - 2) := by
  unfold normA foldA; split_ifs <;> omega

private lemma normB_foldB (b : ℕ) : normB (foldB b) = normB b := by
  unfold normB foldB; split_ifs <;> omega
private lemma normB_add1 (b : ℕ) : normB (foldB b + 1) = normB (b + 1) := by
  unfold normB foldB; split_ifs <;> omega
private lemma normB_sub1 (b : ℕ) : normB (foldB b - 1) = normB (b - 1) := by
  unfold normB foldB; split_ifs <;> omega
private lemma normB_sub2 (b : ℕ) : normB (foldB b - 2) = normB (b - 2) := by
  unfold normB foldB; split_ifs <;> omega

private lemma normC_foldC (c : ℕ) : normC (foldC c) = normC c := by
  unfold normC foldC; split_ifs <;> omega
private lemma normC_add1 (c : ℕ) : normC (foldC c + 1) = normC (c + 1) := by
  unfold normC foldC; split_ifs <;> omega
private lemma normC_sub1 (c : ℕ) : normC (foldC c - 1) = normC (c - 1) := by
  unfold normC foldC; split_ifs <;> omega

private lemma isP_equiv_finite :
    ∀ a : Fin 12, ∀ b : Fin 10, ∀ c : Fin 8,
      isP a.1 b.1 c.1 = !hasPMove a.1 b.1 c.1 := by
  decide

private lemma hasPMove_fold (a b c : ℕ) :
    hasPMove (foldA a) (foldB b) (foldC c) = hasPMove a b c := by
  have hA1 : (1 ≤ foldA a) ↔ (1 ≤ a) := by unfold foldA; split_ifs <;> omega
  have hA2 : (2 ≤ foldA a) ↔ (2 ≤ a) := by unfold foldA; split_ifs <;> omega
  have hB1 : (1 ≤ foldB b) ↔ (1 ≤ b) := by unfold foldB; split_ifs <;> omega
  have hB2 : (2 ≤ foldB b) ↔ (2 ≤ b) := by unfold foldB; split_ifs <;> omega
  have hC1 : (1 ≤ foldC c) ↔ (1 ≤ c) := by unfold foldC; split_ifs <;> omega
  unfold hasPMove isP
  simp only [normA_foldA, normA_sub1, normA_sub2,
    normB_foldB, normB_add1, normB_sub1, normB_sub2,
    normC_foldC, normC_add1, normC_sub1,
    hA1, hA2, hB1, hB2, hC1]

private lemma isP_eq_not_hasPMove (a b c : ℕ) : isP a b c = !hasPMove a b c := by
  have hltA : foldA a < 12 := by unfold foldA; split_ifs <;> omega
  have hltB : foldB b < 10 := by unfold foldB; split_ifs <;> omega
  have hltC : foldC c < 8 := by unfold foldC; split_ifs <;> omega
  have hfin := isP_equiv_finite ⟨foldA a, hltA⟩ ⟨foldB b, hltB⟩ ⟨foldC c, hltC⟩
  have hL : isP (foldA a) (foldB b) (foldC c) = isP a b c := by
    unfold isP; rw [normA_foldA, normB_foldB, normC_foldC]
  rw [hL, hasPMove_fold] at hfin
  exact hfin

private lemma step_from_isP {a b c a' b' c' : ℕ}
    (hp : isP a b c = true) (hs : Step a b c a' b' c') :
    isP a' b' c' = false := by
  have hno : hasPMove a b c = false := by
    have := isP_eq_not_hasPMove a b c
    rw [hp] at this
    cases h : hasPMove a b c <;> rw [h] at this <;> first | rfl | exact absurd this (by decide)
  unfold hasPMove at hno
  rcases Bool.or_eq_false_iff.mp hno with ⟨hno, h6⟩
  rcases Bool.or_eq_false_iff.mp hno with ⟨hno, h5⟩
  rcases Bool.or_eq_false_iff.mp hno with ⟨hno, h4⟩
  rcases Bool.or_eq_false_iff.mp hno with ⟨hno, h3⟩
  rcases Bool.or_eq_false_iff.mp hno with ⟨h1, h2⟩
  rcases hs with ⟨ha, rfl, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl, rfl⟩ | ⟨ha, hc, rfl, rfl, rfl⟩ |
    ⟨hb, rfl, rfl, rfl⟩ | ⟨hb, hc, rfl, rfl, rfl⟩ | ⟨hc, rfl, rfl, rfl⟩
  · simpa [ha] using h1
  · simpa [ha, hb] using h2
  · simpa [ha, hc] using h3
  · simpa [hb] using h4
  · simpa [hb, hc] using h5
  · simpa [hc] using h6

private lemma exists_step_to_isP {a b c : ℕ} (hn : isP a b c = false) :
    ∃ a' b' c', Step a b c a' b' c' ∧ isP a' b' c' = true := by
  have hyes : hasPMove a b c = true := by
    have := isP_eq_not_hasPMove a b c
    rw [hn] at this
    cases h : hasPMove a b c <;> rw [h] at this <;> first | rfl | exact absurd this (by decide)
  unfold hasPMove at hyes
  rcases Bool.or_eq_true_iff.mp hyes with hyes | h6
  · rcases Bool.or_eq_true_iff.mp hyes with hyes | h5
    · rcases Bool.or_eq_true_iff.mp hyes with hyes | h4
      · rcases Bool.or_eq_true_iff.mp hyes with hyes | h3
        · rcases Bool.or_eq_true_iff.mp hyes with h1 | h2
          · rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hp⟩
            exact ⟨_, _, _, Or.inl ⟨of_decide_eq_true ha, rfl, rfl, rfl⟩, hp⟩
          · rcases Bool.and_eq_true_iff.mp h2 with ⟨hab, hp⟩
            obtain ⟨ha, hb⟩ := of_decide_eq_true hab
            exact ⟨_, _, _, Or.inr (Or.inl ⟨ha, hb, rfl, rfl, rfl⟩), hp⟩
        · rcases Bool.and_eq_true_iff.mp h3 with ⟨hac, hp⟩
          obtain ⟨ha, hc⟩ := of_decide_eq_true hac
          exact ⟨_, _, _, Or.inr (Or.inr (Or.inl ⟨ha, hc, rfl, rfl, rfl⟩)), hp⟩
      · rcases Bool.and_eq_true_iff.mp h4 with ⟨hb, hp⟩
        exact ⟨_, _, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨of_decide_eq_true hb, rfl, rfl, rfl⟩))), hp⟩
    · rcases Bool.and_eq_true_iff.mp h5 with ⟨hbc, hp⟩
      obtain ⟨hb, hc⟩ := of_decide_eq_true hbc
      exact ⟨_, _, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc, rfl, rfl, rfl⟩)))), hp⟩
  · rcases Bool.and_eq_true_iff.mp h6 with ⟨hc, hp⟩
    exact ⟨_, _, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨of_decide_eq_true hc, rfl, rfl, rfl⟩)))), hp⟩

private lemma isP_4m_add_1 (m : ℕ) : isP (4 * m + 1) 0 0 = true := by
  unfold isP normA normB normC
  by_cases h : 4 * m + 1 < 8
  · have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> decide
  · have hmod : (4 * m + 1) % 2 = 1 := by omega
    simp [h, hmod]
    decide

private lemma isP_4m_add_2 (m : ℕ) : isP (4 * m + 2) 0 0 = false := by
  unfold isP normA normB normC
  by_cases h : 4 * m + 2 < 8
  · have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> decide
  · have hmod : (4 * m + 2) % 2 = 0 := by omega
    simp [h, hmod]
    decide

/-! ### Part 2: Degree invariants on `Finset (Sym2 (Fin n))` -/

def deg {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ :=
  (E.filter fun e => v ∈ e).card

def numA {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  (Finset.univ.filter fun v : Fin n => deg E v = 0).card

def numD1 {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  (Finset.univ.filter fun v : Fin n => deg E v = 1).card

def p2Edges {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  E.filter fun e => ∀ v ∈ e, deg E v = 1

def numB {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  (p2Edges E).card

def numC {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  numD1 E / 2 - numB E

private lemma card_verts_of_not_isDiag {n : ℕ} {e : Sym2 (Fin n)} (hnd : ¬ e.IsDiag) :
    (Finset.univ.filter fun v : Fin n => v ∈ e).card = 2 := by
  induction e using Sym2.ind with
  | _ u w =>
    have hne : u ≠ w := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hset : (Finset.univ.filter fun v : Fin n => v ∈ s(u, w)) = {u, w} := by
      ext v; simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hne]

private lemma sum_deg_eq_two_mul_card {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    ∑ v : Fin n, deg E v = 2 * E.card := by
  unfold deg
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ e ∈ E, (∑ v : Fin n, if v ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [← Finset.card_filter]
    exact card_verts_of_not_isDiag (hdiag e he)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_le_n_of_degOK {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hdeg : DegOK E) : E.card ≤ n := by
  have h1 := sum_deg_eq_two_mul_card E hdiag
  have h2 : ∑ v : Fin n, deg E v ≤ ∑ _v : Fin n, 2 :=
    Finset.sum_le_sum fun v _ => hdeg v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

private lemma even_numD1 {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hdeg : DegOK E) :
    2 ∣ numD1 E := by
  have hsum := sum_deg_eq_two_mul_card E hdiag
  have hsplit : ∑ v : Fin n, deg E v =
      numD1 E + 2 * (Finset.univ.filter fun v : Fin n => deg E v = 2).card := by
    have h1 : ∀ v : Fin n, deg E v = (if deg E v = 1 then 1 else 0) +
        2 * (if deg E v = 2 then 1 else 0) := by
      intro v
      have hv := hdeg v
      change deg E v ≤ 2 at hv
      split_ifs <;> omega
    calc ∑ v : Fin n, deg E v
        = ∑ v : Fin n, ((if deg E v = 1 then 1 else 0) + 2 * (if deg E v = 2 then 1 else 0)) :=
          Finset.sum_congr rfl fun v _ => h1 v
      _ = (∑ v : Fin n, if deg E v = 1 then 1 else 0) +
          2 * (∑ v : Fin n, if deg E v = 2 then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = numD1 E + 2 * (Finset.univ.filter fun v : Fin n => deg E v = 2).card := by
          unfold numD1
          simp only [Finset.card_filter]
  omega

def p2Verts {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ e ∈ p2Edges E, v ∈ e

private lemma p2Verts_subset_d1 {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    p2Verts E ⊆ Finset.univ.filter (fun v => deg E v = 1) := by
  intro v hv
  simp only [p2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨e, he, hve⟩ := hv
  exact (Finset.mem_filter.mp he).2 v hve

private lemma card_p2Verts {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    (p2Verts E).card = 2 * numB E := by
  have hdouble : ∑ v : Fin n, ((p2Edges E).filter fun e => v ∈ e).card = 2 * numB E := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ e ∈ p2Edges E, (∑ v : Fin n, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      exact card_verts_of_not_isDiag (hdiag e (Finset.mem_filter.mp he).1)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hpoint : ∀ v : Fin n, ((p2Edges E).filter fun e => v ∈ e).card =
      if v ∈ p2Verts E then 1 else 0 := by
    intro v
    by_cases hv : v ∈ p2Verts E
    · rw [if_pos hv]
      simp only [p2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨e0, he0, hve0⟩ := hv
      have hdeg1 : deg E v = 1 := (Finset.mem_filter.mp he0).2 v hve0
      have hsub : (p2Edges E).filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have hle : ((p2Edges E).filter fun e => v ∈ e).card ≤ 1 := by
        calc ((p2Edges E).filter fun e => v ∈ e).card
            ≤ (E.filter fun e => v ∈ e).card := Finset.card_le_card hsub
          _ = 1 := hdeg1
      have hpos : 0 < ((p2Edges E).filter fun e => v ∈ e).card :=
        Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0, hve0⟩⟩
      omega
    · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hve
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, he, hve⟩)
  rw [← hdouble]
  simp_rw [hpoint]
  rw [← Finset.card_filter]
  simp

private lemma two_mul_numB_le_numD1 {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) : 2 * numB E ≤ numD1 E := by
  rw [← card_p2Verts E hdiag]
  exact Finset.card_le_card (p2Verts_subset_d1 E)

/-! ### Part 3: Effect of adding a legal edge `s(u, v)` -/

private lemma deg_insert_of_not_mem {n : ℕ} (E : Finset (Sym2 (Fin n))) {u v : Fin n}
    (hmem : s(u, v) ∉ E) (w : Fin n) :
    deg (insert s(u, v) E) w = deg E w + (if w = u ∨ w = v then 1 else 0) := by
  unfold deg
  rw [Finset.filter_insert]
  have hiff : (w ∈ s(u, v)) ↔ (w = u ∨ w = v) := Sym2.mem_iff
  by_cases hw : w = u ∨ w = v
  · rw [if_pos (hiff.mpr hw), if_pos hw, Finset.card_insert_of_notMem]
    intro h
    exact hmem (Finset.mem_filter.mp h).1
  · rw [if_neg (mt hiff.mp hw), if_neg hw, add_zero]

private lemma exists_unique_edge_of_deg_one {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) {v : Fin n} (hv : deg E v = 1) :
    ∃ w : Fin n, w ≠ v ∧ s(v, w) ∈ E ∧ ∀ e ∈ E, v ∈ e → e = s(v, w) := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hv
  have he_mem : e ∈ E.filter (fun e' => v ∈ e') := by rw [he]; simp
  obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he_mem
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  have hne : v ≠ w := by simpa [Sym2.mk_isDiag_iff] using hdiag _ heE
  refine ⟨w, hne.symm, heE, fun e' he' hve' => ?_⟩
  have : e' ∈ E.filter (fun e'' => v ∈ e'') := Finset.mem_filter.mpr ⟨he', hve'⟩
  rw [he, Finset.mem_singleton] at this
  exact this

private lemma card_filter_change_two {n : ℕ} (P Q : Fin n → Prop)
    [DecidablePred P] [DecidablePred Q] {u v : Fin n} (huv : u ≠ v)
    (hother : ∀ w : Fin n, w ≠ u → w ≠ v → (P w ↔ Q w)) :
    (Finset.univ.filter P).card + (if Q u then 1 else 0) + (if Q v then 1 else 0) =
    (Finset.univ.filter Q).card + (if P u then 1 else 0) + (if P v then 1 else 0) := by
  simp_rw [Finset.card_filter]
  have h1 : ∀ w : Fin n, w ∉ ({u, v} : Finset (Fin n)) →
      (if P w then 1 else 0) = (if Q w then 1 else 0) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [hother w hw.1 hw.2]
  have hdiff : ∑ w ∈ Finset.univ \ {u, v}, (if P w then 1 else 0) =
      ∑ w ∈ Finset.univ \ {u, v}, (if Q w then 1 else 0) :=
    Finset.sum_congr rfl fun w hw => h1 w (Finset.mem_sdiff.mp hw).2
  have hP := Finset.sum_sdiff (Finset.subset_univ ({u, v} : Finset (Fin n)))
    (f := fun w => if P w then 1 else 0)
  have hQ := Finset.sum_sdiff (Finset.subset_univ ({u, v} : Finset (Fin n)))
    (f := fun w => if Q w then 1 else 0)
  rw [Finset.sum_pair huv] at hP hQ
  omega

private lemma numA_insert_rel {n : ℕ} (E : Finset (Sym2 (Fin n))) {u v : Fin n}
    (huv : u ≠ v) (hmem : s(u, v) ∉ E) :
    numA (insert s(u, v) E) + (if deg E u = 0 then 1 else 0) + (if deg E v = 0 then 1 else 0) =
    numA E + (if deg (insert s(u, v) E) u = 0 then 1 else 0) +
      (if deg (insert s(u, v) E) v = 0 then 1 else 0) := by
  unfold numA
  exact card_filter_change_two (fun w => deg (insert s(u, v) E) w = 0) (fun w => deg E w = 0) huv
    (fun w hwu hwv => by rw [deg_insert_of_not_mem E hmem w]; simp [hwu, hwv])

private lemma numD1_insert_rel {n : ℕ} (E : Finset (Sym2 (Fin n))) {u v : Fin n}
    (huv : u ≠ v) (hmem : s(u, v) ∉ E) :
    numD1 (insert s(u, v) E) + (if deg E u = 1 then 1 else 0) + (if deg E v = 1 then 1 else 0) =
    numD1 E + (if deg (insert s(u, v) E) u = 1 then 1 else 0) +
      (if deg (insert s(u, v) E) v = 1 then 1 else 0) := by
  unfold numD1
  exact card_filter_change_two (fun w => deg (insert s(u, v) E) w = 1) (fun w => deg E w = 1) huv
    (fun w hwu hwv => by rw [deg_insert_of_not_mem E hmem w]; simp [hwu, hwv])

private lemma step_of_insert_edge {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hdeg : DegOK E)
    {e : Sym2 (Fin n)} (hnd : ¬ e.IsDiag) (hmem : e ∉ E) (hdeg' : DegOK (insert e E)) :
    Step (numA E) (numB E) (numC E)
      (numA (insert e E)) (numB (insert e E)) (numC (insert e E)) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hdiag' : ∀ e' ∈ insert s(u, v) E, ¬ e'.IsDiag := by
      intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | he'
      · exact hnd
      · exact hdiag e' he'
    have hdeg_u_le : deg E u ≤ 1 := by
      have h1 := hdeg' u
      change deg (insert s(u, v) E) u ≤ 2 at h1
      rw [deg_insert_of_not_mem E hmem u] at h1
      simp at h1; omega
    have hdeg_v_le : deg E v ≤ 1 := by
      have h1 := hdeg' v
      change deg (insert s(u, v) E) v ≤ 2 at h1
      rw [deg_insert_of_not_mem E hmem v] at h1
      simp at h1; omega
    have hother : ∀ w : Fin n, w ≠ u → w ≠ v → deg (insert s(u, v) E) w = deg E w := by
      intro w hwu hwv
      rw [deg_insert_of_not_mem E hmem w]
      simp [hwu, hwv]
    have hdu : deg (insert s(u, v) E) u = deg E u + 1 := by
      rw [deg_insert_of_not_mem E hmem u]; simp
    have hdv : deg (insert s(u, v) E) v = deg E v + 1 := by
      rw [deg_insert_of_not_mem E hmem v]; simp
    have hA_chg := numA_insert_rel E huv hmem
    have hD1_chg := numD1_insert_rel E huv hmem
    have heven := even_numD1 E hdiag hdeg
    have heven' := even_numD1 (insert s(u, v) E) hdiag' hdeg'
    have hle := two_mul_numB_le_numD1 E hdiag
    have hle' := two_mul_numB_le_numD1 (insert s(u, v) E) hdiag'
    have hp2_other : ∀ e' ∈ E, u ∉ e' → v ∉ e' →
        ((∀ w ∈ e', deg (insert s(u, v) E) w = 1) ↔ (∀ w ∈ e', deg E w = 1)) := by
      intro e' _ hu' hv'
      constructor <;> intro h w hw
      · rw [← hother w (fun heq => hu' (heq ▸ hw)) (fun heq => hv' (heq ▸ hw))]
        exact h w hw
      · rw [hother w (fun heq => hu' (heq ▸ hw)) (fun heq => hv' (heq ▸ hw))]
        exact h w hw
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg_u_le with hu0 | hu1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg_v_le with hv0 | hv1
    · -- Case (0, 0): (a - 2, b + 1, c)
      have ha2 : 2 ≤ numA E := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun w => deg E w = 0) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [hu0, hv0]
        calc 2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair huv).symm
          _ ≤ numA E := Finset.card_le_card hsub
      have hA : numA (insert s(u, v) E) = numA E - 2 := by
        simp [hdu, hdv, hu0, hv0] at hA_chg; omega
      have hD1 : numD1 (insert s(u, v) E) = numD1 E + 2 := by
        simp [hdu, hdv, hu0, hv0] at hD1_chg; omega
      have hp2_eq : p2Edges (insert s(u, v) E) = insert s(u, v) (p2Edges E) := by
        ext e'
        simp only [p2Edges, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | he', hall⟩
          · exact Or.inl rfl
          · right
            have hu' : u ∉ e' := fun h => by
              have : 0 < deg E u := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
              omega
            have hv' : v ∉ e' := fun h => by
              have : 0 < deg E v := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
              omega
            exact ⟨he', (hp2_other e' he' hu' hv').mp hall⟩
        · rintro (rfl | ⟨he', hall⟩)
          · refine ⟨Or.inl rfl, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp [hdu, hdv, hu0, hv0]
          · have hu' : u ∉ e' := fun h => by
              have : 0 < deg E u := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
              omega
            have hv' : v ∉ e' := fun h => by
              have : 0 < deg E v := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
              omega
            exact ⟨Or.inr he', (hp2_other e' he' hu' hv').mpr hall⟩
      have hB : numB (insert s(u, v) E) = numB E + 1 := by
        unfold numB
        rw [hp2_eq, Finset.card_insert_of_notMem]
        intro h
        exact hmem (Finset.mem_filter.mp h).1
      left
      refine ⟨ha2, hA, hB, ?_⟩
      unfold numC; omega
    · -- Case (0, 1)
      have ha1 : 1 ≤ numA E := Finset.card_pos.mpr ⟨u, by simp [hu0]⟩
      have hA : numA (insert s(u, v) E) = numA E - 1 := by
        simp [hdu, hdv, hu0, hv1] at hA_chg; omega
      have hD1 : numD1 (insert s(u, v) E) = numD1 E := by
        simp [hdu, hdv, hu0, hv1] at hD1_chg; omega
      obtain ⟨w, hwv, hvwE, hvw_uniq⟩ := exists_unique_edge_of_deg_one E hdiag hv1
      by_cases hdw : deg E w = 1
      · have hvw_p2 : s(v, w) ∈ p2Edges E := by
          refine Finset.mem_filter.mpr ⟨hvwE, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        have hb1 : 1 ≤ numB E := Finset.card_pos.mpr ⟨s(v, w), hvw_p2⟩
        have hp2_eq : p2Edges (insert s(u, v) E) = (p2Edges E).erase s(v, w) := by
          ext e'
          simp only [p2Edges, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | he', hall⟩
            · have := hall v (by simp); omega
            · have hv' : v ∉ e' := fun h => by have := hall v h; omega
              have hu' : u ∉ e' := fun h => by
                have : 0 < deg E u := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
                omega
              have hne : e' ≠ s(v, w) := fun h => hv' (by rw [h]; simp)
              exact ⟨hne, he', (hp2_other e' he' hu' hv').mp hall⟩
          · rintro ⟨hne, he', hall⟩
            have hv' : v ∉ e' := fun h => hne (hvw_uniq e' he' h)
            have hu' : u ∉ e' := fun h => by
              have : 0 < deg E u := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
              omega
            exact ⟨Or.inr he', (hp2_other e' he' hu' hv').mpr hall⟩
        have hB : numB (insert s(u, v) E) = numB E - 1 := by
          unfold numB; rw [hp2_eq, Finset.card_erase_of_mem hvw_p2]
        right; left
        refine ⟨ha1, hb1, hA, hB, ?_⟩
        unfold numC; omega
      · have hv_not_p2 : v ∉ p2Verts E := by
          intro h
          simp only [p2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at h
          obtain ⟨e', he'p2, hve'⟩ := h
          have heq := hvw_uniq e' (Finset.mem_filter.mp he'p2).1 hve'
          rw [heq] at he'p2
          exact hdw ((Finset.mem_filter.mp he'p2).2 w (by simp))
        have hc1 : 1 ≤ numC E := by
          have hssub : p2Verts E ⊂ Finset.univ.filter (fun z => deg E z = 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨p2Verts_subset_d1 E, fun h =>
              hv_not_p2 (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩)⟩
          have hlt := Finset.card_lt_card hssub
          rw [card_p2Verts E hdiag] at hlt
          unfold numC numD1 at *; omega
        have hp2_eq : p2Edges (insert s(u, v) E) = p2Edges E := by
          ext e'
          simp only [p2Edges, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | he', hall⟩
            · have := hall v (by simp); omega
            · have hv' : v ∉ e' := fun h => by have := hall v h; omega
              have hu' : u ∉ e' := fun h => by
                have : 0 < deg E u := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
                omega
              exact ⟨he', (hp2_other e' he' hu' hv').mp hall⟩
          · rintro ⟨he', hall⟩
            have hv' : v ∉ e' := fun h => by
              have heq := hvw_uniq e' he' h
              rw [heq] at hall
              exact hdw (hall w (by simp))
            have hu' : u ∉ e' := fun h => by
              have : 0 < deg E u := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
              omega
            exact ⟨Or.inr he', (hp2_other e' he' hu' hv').mpr hall⟩
        have hB : numB (insert s(u, v) E) = numB E := by unfold numB; rw [hp2_eq]
        right; right; left
        refine ⟨ha1, hc1, hA, hB, ?_⟩
        unfold numC; omega
    · -- Case (1, 0)
      have ha1 : 1 ≤ numA E := Finset.card_pos.mpr ⟨v, by simp [hv0]⟩
      have hA : numA (insert s(u, v) E) = numA E - 1 := by
        simp [hdu, hdv, hu1, hv0] at hA_chg; omega
      have hD1 : numD1 (insert s(u, v) E) = numD1 E := by
        simp [hdu, hdv, hu1, hv0] at hD1_chg; omega
      obtain ⟨w, hwu, huwE, huw_uniq⟩ := exists_unique_edge_of_deg_one E hdiag hu1
      by_cases hdw : deg E w = 1
      · have huw_p2 : s(u, w) ∈ p2Edges E := by
          refine Finset.mem_filter.mpr ⟨huwE, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        have hb1 : 1 ≤ numB E := Finset.card_pos.mpr ⟨s(u, w), huw_p2⟩
        have hp2_eq : p2Edges (insert s(u, v) E) = (p2Edges E).erase s(u, w) := by
          ext e'
          simp only [p2Edges, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | he', hall⟩
            · have := hall u (by simp); omega
            · have hu' : u ∉ e' := fun h => by have := hall u h; omega
              have hv' : v ∉ e' := fun h => by
                have : 0 < deg E v := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
                omega
              have hne : e' ≠ s(u, w) := fun h => hu' (by rw [h]; simp)
              exact ⟨hne, he', (hp2_other e' he' hu' hv').mp hall⟩
          · rintro ⟨hne, he', hall⟩
            have hu' : u ∉ e' := fun h => hne (huw_uniq e' he' h)
            have hv' : v ∉ e' := fun h => by
              have : 0 < deg E v := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
              omega
            exact ⟨Or.inr he', (hp2_other e' he' hu' hv').mpr hall⟩
        have hB : numB (insert s(u, v) E) = numB E - 1 := by
          unfold numB; rw [hp2_eq, Finset.card_erase_of_mem huw_p2]
        right; left
        refine ⟨ha1, hb1, hA, hB, ?_⟩
        unfold numC; omega
      · have hu_not_p2 : u ∉ p2Verts E := by
          intro h
          simp only [p2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at h
          obtain ⟨e', he'p2, hue'⟩ := h
          have heq := huw_uniq e' (Finset.mem_filter.mp he'p2).1 hue'
          rw [heq] at he'p2
          exact hdw ((Finset.mem_filter.mp he'p2).2 w (by simp))
        have hc1 : 1 ≤ numC E := by
          have hssub : p2Verts E ⊂ Finset.univ.filter (fun z => deg E z = 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨p2Verts_subset_d1 E, fun h =>
              hu_not_p2 (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1⟩)⟩
          have hlt := Finset.card_lt_card hssub
          rw [card_p2Verts E hdiag] at hlt
          unfold numC numD1 at *; omega
        have hp2_eq : p2Edges (insert s(u, v) E) = p2Edges E := by
          ext e'
          simp only [p2Edges, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | he', hall⟩
            · have := hall u (by simp); omega
            · have hu' : u ∉ e' := fun h => by have := hall u h; omega
              have hv' : v ∉ e' := fun h => by
                have : 0 < deg E v := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
                omega
              exact ⟨he', (hp2_other e' he' hu' hv').mp hall⟩
          · rintro ⟨he', hall⟩
            have hu' : u ∉ e' := fun h => by
              have heq := huw_uniq e' he' h
              rw [heq] at hall
              exact hdw (hall w (by simp))
            have hv' : v ∉ e' := fun h => by
              have : 0 < deg E v := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', h⟩⟩
              omega
            exact ⟨Or.inr he', (hp2_other e' he' hu' hv').mpr hall⟩
        have hB : numB (insert s(u, v) E) = numB E := by unfold numB; rw [hp2_eq]
        right; right; left
        refine ⟨ha1, hc1, hA, hB, ?_⟩
        unfold numC; omega
    · -- Case (1, 1)
      have hA : numA (insert s(u, v) E) = numA E := by
        simp [hdu, hdv, hu1, hv1] at hA_chg; omega
      have hD1 : numD1 (insert s(u, v) E) + 2 = numD1 E := by
        simp [hdu, hdv, hu1, hv1] at hD1_chg; omega
      obtain ⟨wu, hwu, huwE, huw_uniq⟩ := exists_unique_edge_of_deg_one E hdiag hu1
      obtain ⟨wv, hwv, hvwE, hvw_uniq⟩ := exists_unique_edge_of_deg_one E hdiag hv1
      have hed_ne : s(u, wu) ≠ s(v, wv) := by
        intro h
        have hv_in : v ∈ s(u, wu) := by rw [h]; simp
        rcases Sym2.mem_iff.mp hv_in with rfl | rfl
        · exact huv rfl
        · exact hmem huwE
      have hp2_char : p2Edges (insert s(u, v) E) = ((p2Edges E).erase s(u, wu)).erase s(v, wv) := by
        ext e'
        simp only [p2Edges, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | he', hall⟩
          · have := hall u (by simp); omega
          · have hu' : u ∉ e' := fun h => by have := hall u h; omega
            have hv' : v ∉ e' := fun h => by have := hall v h; omega
            refine ⟨fun h => hv' (by rw [h]; simp), fun h => hu' (by rw [h]; simp),
              he', (hp2_other e' he' hu' hv').mp hall⟩
        · rintro ⟨hnev, hneu, he', hall⟩
          have hu' : u ∉ e' := fun h => hneu (huw_uniq e' he' h)
          have hv' : v ∉ e' := fun h => hnev (hvw_uniq e' he' h)
          exact ⟨Or.inr he', (hp2_other e' he' hu' hv').mpr hall⟩
      by_cases h1 : deg E wu = 1 <;> by_cases h2 : deg E wv = 1
      · have hm1 : s(u, wu) ∈ p2Edges E := Finset.mem_filter.mpr ⟨huwE, fun z hz => by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
        have hm2 : s(v, wv) ∈ (p2Edges E).erase s(u, wu) :=
          Finset.mem_erase.mpr ⟨hed_ne.symm, Finset.mem_filter.mpr ⟨hvwE, fun z hz => by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩⟩
        have hb2 : 2 ≤ numB E := by
          have hsub : ({s(u, wu), s(v, wv)} : Finset (Sym2 (Fin n))) ⊆ p2Edges E := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hm1
            · rw [Finset.mem_singleton] at hx; rw [hx]; exact Finset.mem_of_mem_erase hm2
          calc 2 = ({s(u, wu), s(v, wv)} : Finset (Sym2 (Fin n))).card :=
                (Finset.card_pair hed_ne).symm
            _ ≤ numB E := Finset.card_le_card hsub
        have hB : numB (insert s(u, v) E) = numB E - 2 := by
          unfold numB
          rw [hp2_char, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1]
          omega
        right; right; right; left
        refine ⟨hb2, hA, hB, ?_⟩
        unfold numC; omega
      · have hm1 : s(u, wu) ∈ p2Edges E := Finset.mem_filter.mpr ⟨huwE, fun z hz => by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
        have hnot2 : s(v, wv) ∉ p2Edges E := fun h => h2 ((Finset.mem_filter.mp h).2 wv (by simp))
        have hb1 : 1 ≤ numB E := Finset.card_pos.mpr ⟨s(u, wu), hm1⟩
        have hv_not_p2 : v ∉ p2Verts E := by
          intro h
          simp only [p2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at h
          obtain ⟨e', he'p2, hve'⟩ := h
          exact hnot2 (hvw_uniq e' (Finset.mem_filter.mp he'p2).1 hve' ▸ he'p2)
        have hc1 : 1 ≤ numC E := by
          have hssub : p2Verts E ⊂ Finset.univ.filter (fun z => deg E z = 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨p2Verts_subset_d1 E, fun h =>
              hv_not_p2 (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩)⟩
          have hlt := Finset.card_lt_card hssub
          rw [card_p2Verts E hdiag] at hlt
          unfold numC numD1 at *; omega
        have hB : numB (insert s(u, v) E) = numB E - 1 := by
          unfold numB
          rw [hp2_char, Finset.erase_eq_of_notMem (fun h => hnot2 (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hm1]
        right; right; right; right; left
        refine ⟨hb1, hc1, hA, hB, ?_⟩
        unfold numC; omega
      · have hm2 : s(v, wv) ∈ p2Edges E := Finset.mem_filter.mpr ⟨hvwE, fun z hz => by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
        have hnot1 : s(u, wu) ∉ p2Edges E := fun h => h1 ((Finset.mem_filter.mp h).2 wu (by simp))
        have hb1 : 1 ≤ numB E := Finset.card_pos.mpr ⟨s(v, wv), hm2⟩
        have hu_not_p2 : u ∉ p2Verts E := by
          intro h
          simp only [p2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at h
          obtain ⟨e', he'p2, hue'⟩ := h
          exact hnot1 (huw_uniq e' (Finset.mem_filter.mp he'p2).1 hue' ▸ he'p2)
        have hc1 : 1 ≤ numC E := by
          have hssub : p2Verts E ⊂ Finset.univ.filter (fun z => deg E z = 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨p2Verts_subset_d1 E, fun h =>
              hu_not_p2 (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1⟩)⟩
          have hlt := Finset.card_lt_card hssub
          rw [card_p2Verts E hdiag] at hlt
          unfold numC numD1 at *; omega
        have hB : numB (insert s(u, v) E) = numB E - 1 := by
          unfold numB
          rw [hp2_char, Finset.erase_eq_of_notMem hnot1, Finset.card_erase_of_mem hm2]
        right; right; right; right; left
        refine ⟨hb1, hc1, hA, hB, ?_⟩
        unfold numC; omega
      · have hnot1 : s(u, wu) ∉ p2Edges E := fun h => h1 ((Finset.mem_filter.mp h).2 wu (by simp))
        have hnot2 : s(v, wv) ∉ p2Edges E := fun h => h2 ((Finset.mem_filter.mp h).2 wv (by simp))
        have hu_not_p2 : u ∉ p2Verts E := by
          intro h
          simp only [p2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at h
          obtain ⟨e', he'p2, hue'⟩ := h
          exact hnot1 (huw_uniq e' (Finset.mem_filter.mp he'p2).1 hue' ▸ he'p2)
        have hc1 : 1 ≤ numC E := by
          have hssub : p2Verts E ⊂ Finset.univ.filter (fun z => deg E z = 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨p2Verts_subset_d1 E, fun h =>
              hu_not_p2 (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1⟩)⟩
          have hlt := Finset.card_lt_card hssub
          rw [card_p2Verts E hdiag] at hlt
          unfold numC numD1 at *; omega
        have hB : numB (insert s(u, v) E) = numB E := by
          unfold numB
          rw [hp2_char, Finset.erase_eq_of_notMem hnot1, Finset.erase_eq_of_notMem hnot2]
        right; right; right; right; right
        refine ⟨hc1, hA, hB, ?_⟩
        unfold numC; omega

/-! ### Part 4: Realizing any `(a, b, c)` step by a legal edge addition -/

private lemma degOK_insert_of_le_one {n : ℕ} (E : Finset (Sym2 (Fin n))) (hdeg : DegOK E)
    {u v : Fin n} (hmem : s(u, v) ∉ E) (hu : deg E u ≤ 1) (hv : deg E v ≤ 1) :
    DegOK (insert s(u, v) E) := by
  intro w
  change deg (insert s(u, v) E) w ≤ 2
  rw [deg_insert_of_not_mem E hmem w]
  by_cases hw : w = u ∨ w = v
  · rw [if_pos hw]
    rcases hw with rfl | rfl <;> omega
  · rw [if_neg hw, add_zero]
    exact hdeg w

private lemma exists_edge_for_step {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hdeg : DegOK E)
    {a' b' c' : ℕ} (hs : Step (numA E) (numB E) (numC E) a' b' c') :
    ∃ e : Sym2 (Fin n), ¬ e.IsDiag ∧ e ∉ E ∧ DegOK (insert e E) ∧
      numA (insert e E) = a' ∧ numB (insert e E) = b' ∧ numC (insert e E) = c' := by
  have heven := even_numD1 E hdiag hdeg
  have hle := two_mul_numB_le_numD1 E hdiag
  let R := (Finset.univ.filter fun v : Fin n => deg E v = 1) \ p2Verts E
  have hRcard : R.card = 2 * numC E := by
    have h1 : R.card = (Finset.univ.filter fun v : Fin n => deg E v = 1).card - (p2Verts E).card := by
      dsimp [R]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (p2Verts_subset_d1 E)]
    rw [card_p2Verts E hdiag] at h1
    change R.card = numD1 E - 2 * numB E at h1
    unfold numC; omega
  rcases hs with ⟨ha2, rfl, rfl, rfl⟩ | ⟨ha1, hb1, rfl, rfl, rfl⟩ | ⟨ha1, hc1, rfl, rfl, rfl⟩ |
    ⟨hb2, rfl, rfl, rfl⟩ | ⟨hb1, hc1, rfl, rfl, rfl⟩ | ⟨hc1, rfl, rfl, rfl⟩
  · -- (a - 2, b + 1, c)
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < numA E)
    have hu0 : deg E u = 0 := (Finset.mem_filter.mp hu).2
    have hv0 : deg E v = 0 := (Finset.mem_filter.mp hv).2
    have hmem : s(u, v) ∉ E := fun h => by
      have : 0 < deg E u := Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨h, by simp⟩⟩
      omega
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    have hdeg' := degOK_insert_of_le_one E hdeg hmem (by omega) (by omega)
    have hst := step_of_insert_edge E hdiag hdeg hnd hmem hdeg'
    have hA_chg := numA_insert_rel E huv hmem
    have hdu : deg (insert s(u, v) E) u = 1 := by rw [deg_insert_of_not_mem E hmem u]; simp [hu0]
    have hdv : deg (insert s(u, v) E) v = 1 := by rw [deg_insert_of_not_mem E hmem v]; simp [hv0]
    have hA' : numA (insert s(u, v) E) = numA E - 2 := by
      simp [hdu, hdv, hu0, hv0] at hA_chg; omega
    rcases hst with ⟨_, _, hB', hC'⟩ | ⟨_, _, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ |
      ⟨_, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ | ⟨_, hA1, _, _⟩
    · exact ⟨s(u, v), hnd, hmem, hdeg', hA', hB', hC'⟩
    all_goals omega
  · -- (a - 1, b - 1, c + 1)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < numA E)
    have hu0 : deg E u = 0 := (Finset.mem_filter.mp hu).2
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < numB E)
    have he0deg : ∀ z ∈ e0, deg E z = 1 := (Finset.mem_filter.mp he0).2
    obtain ⟨v, w, rfl⟩ : ∃ v w, e0 = s(v, w) := Sym2.ind (fun v w => ⟨v, w, rfl⟩) e0
    have hv1 : deg E v = 1 := he0deg v (by simp)
    have huv : u ≠ v := fun h => by subst h; omega
    have hmem : s(u, v) ∉ E := fun h => by
      have : 0 < deg E u := Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨h, by simp⟩⟩
      omega
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    have hdeg' := degOK_insert_of_le_one E hdeg hmem (by omega) (by omega)
    have hst := step_of_insert_edge E hdiag hdeg hnd hmem hdeg'
    have hdu : deg (insert s(u, v) E) u = 1 := by rw [deg_insert_of_not_mem E hmem u]; simp [hu0]
    have hdv : deg (insert s(u, v) E) v = 2 := by rw [deg_insert_of_not_mem E hmem v]; simp [hv1]
    have hA_chg := numA_insert_rel E huv hmem
    have hA' : numA (insert s(u, v) E) = numA E - 1 := by
      simp [hdu, hdv, hu0, hv1] at hA_chg; omega
    have hsub : p2Edges (insert s(u, v) E) ⊂ p2Edges E := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩
      · intro e' he'
        obtain ⟨h1, hall⟩ := Finset.mem_filter.mp he'
        rcases Finset.mem_insert.mp h1 with rfl | h1
        · have := hall v (by simp); omega
        · have hv' : v ∉ e' := fun h => by have := hall v h; omega
          have hu' : u ∉ e' := fun h => by
            have : 0 < deg E u := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨h1, h⟩⟩
            omega
          refine Finset.mem_filter.mpr ⟨h1, fun z hz => ?_⟩
          have hne_u : z ≠ u := fun h => hu' (h ▸ hz)
          have hne_v : z ≠ v := fun h => hv' (h ▸ hz)
          have := hall z hz
          rw [deg_insert_of_not_mem E hmem z] at this
          simpa [hne_u, hne_v] using this
      · have : s(v, w) ∈ p2Edges (insert s(u, v) E) := heq ▸ he0
        have := (Finset.mem_filter.mp this).2 v (by simp)
        omega
    have hBlt : numB (insert s(u, v) E) < numB E := Finset.card_lt_card hsub
    rcases hst with ⟨_, hA1, _, _⟩ | ⟨_, _, _, hB', hC'⟩ | ⟨_, _, _, hB1, _⟩ |
      ⟨_, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ | ⟨_, hA1, _, _⟩
    · omega
    · exact ⟨s(u, v), hnd, hmem, hdeg', hA', hB', hC'⟩
    all_goals omega
  · -- (a - 1, b, c)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < numA E)
    have hu0 : deg E u = 0 := (Finset.mem_filter.mp hu).2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hv1 : deg E v = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    have hv_not_p2 : v ∉ p2Verts E := (Finset.mem_sdiff.mp hv).2
    have huv : u ≠ v := fun h => by subst h; omega
    have hmem : s(u, v) ∉ E := fun h => by
      have : 0 < deg E u := Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨h, by simp⟩⟩
      omega
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    have hdeg' := degOK_insert_of_le_one E hdeg hmem (by omega) (by omega)
    have hst := step_of_insert_edge E hdiag hdeg hnd hmem hdeg'
    have hdu : deg (insert s(u, v) E) u = 1 := by rw [deg_insert_of_not_mem E hmem u]; simp [hu0]
    have hdv : deg (insert s(u, v) E) v = 2 := by rw [deg_insert_of_not_mem E hmem v]; simp [hv1]
    have hA_chg := numA_insert_rel E huv hmem
    have hA' : numA (insert s(u, v) E) = numA E - 1 := by
      simp [hdu, hdv, hu0, hv1] at hA_chg; omega
    have hsub : p2Edges E ⊆ p2Edges (insert s(u, v) E) := by
      intro e' he'
      have he'E := (Finset.mem_filter.mp he').1
      have hu' : u ∉ e' := fun h => by
        have : 0 < deg E u := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he'E, h⟩⟩
        omega
      have hv' : v ∉ e' := fun h => hv_not_p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e', he', h⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem he'E, fun z hz => ?_⟩
      have hne_u : z ≠ u := fun h => hu' (h ▸ hz)
      have hne_v : z ≠ v := fun h => hv' (h ▸ hz)
      rw [deg_insert_of_not_mem E hmem z]
      simp [hne_u, hne_v, (Finset.mem_filter.mp he').2 z hz]
    have hBle : numB E ≤ numB (insert s(u, v) E) := Finset.card_le_card hsub
    rcases hst with ⟨_, hA1, _, _⟩ | ⟨_, _, _, hB1, _⟩ | ⟨_, _, _, hB', hC'⟩ |
      ⟨_, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ | ⟨_, hA1, _, _⟩
    · omega
    · omega
    · exact ⟨s(u, v), hnd, hmem, hdeg', hA', hB', hC'⟩
    all_goals omega
  · -- (a, b - 2, c + 1)
    obtain ⟨e1, he1, e2, he2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < numB E)
    have he1E : e1 ∈ E := (Finset.mem_filter.mp he1).1
    have he2E : e2 ∈ E := (Finset.mem_filter.mp he2).1
    obtain ⟨u, w1, rfl⟩ : ∃ u w1, e1 = s(u, w1) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e1
    obtain ⟨v, w2, rfl⟩ : ∃ v w2, e2 = s(v, w2) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e2
    have hu1 : deg E u = 1 := (Finset.mem_filter.mp he1).2 u (by simp)
    have hv1 : deg E v = 1 := (Finset.mem_filter.mp he2).2 v (by simp)
    have huv : u ≠ v := fun h => by
      subst h
      have h1 : s(u, w1) ∈ E.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨he1E, by simp⟩
      have h2 : s(u, w2) ∈ E.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨he2E, by simp⟩
      have hcard : 2 ≤ deg E u := by
        calc 2 = ({s(u, w1), s(u, w2)} : Finset (Sym2 (Fin n))).card := (Finset.card_pair hne12).symm
          _ ≤ deg E u := Finset.card_le_card (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h1
            · rw [Finset.mem_singleton] at hx; exact hx ▸ h2)
      omega
    have hmem : s(u, v) ∉ E := fun h => by
      have h1 : s(u, w1) ∈ E.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨he1E, by simp⟩
      have h2 : s(u, v) ∈ E.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨h, by simp⟩
      have hne_e : s(u, w1) ≠ s(u, v) := fun heq => by
        have hv_in : v ∈ s(u, w1) := by rw [heq]; simp
        have h1' : s(u, w1) ∈ E.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he1E, hv_in⟩
        have h2' : s(v, w2) ∈ E.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he2E, by simp⟩
        have hcard : 2 ≤ deg E v := by
          calc 2 = ({s(u, w1), s(v, w2)} : Finset (Sym2 (Fin n))).card := (Finset.card_pair hne12).symm
            _ ≤ deg E v := Finset.card_le_card (by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact h1'
              · rw [Finset.mem_singleton] at hx; exact hx ▸ h2')
        omega
      have hcard : 2 ≤ deg E u := by
        calc 2 = ({s(u, w1), s(u, v)} : Finset (Sym2 (Fin n))).card := (Finset.card_pair hne_e).symm
          _ ≤ deg E u := Finset.card_le_card (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h1
            · rw [Finset.mem_singleton] at hx; exact hx ▸ h2)
      omega
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    have hdeg' := degOK_insert_of_le_one E hdeg hmem (by omega) (by omega)
    have hst := step_of_insert_edge E hdiag hdeg hnd hmem hdeg'
    have hdu : deg (insert s(u, v) E) u = 2 := by rw [deg_insert_of_not_mem E hmem u]; simp [hu1]
    have hdv : deg (insert s(u, v) E) v = 2 := by rw [deg_insert_of_not_mem E hmem v]; simp [hv1]
    have hsub : p2Edges (insert s(u, v) E) ⊆ ((p2Edges E).erase s(u, w1)).erase s(v, w2) := by
      intro e' he'
      obtain ⟨h1, hall⟩ := Finset.mem_filter.mp he'
      rcases Finset.mem_insert.mp h1 with rfl | he'E
      · have := hall u (by simp); omega
      · have hu' : u ∉ e' := fun h => by have := hall u h; omega
        have hv' : v ∉ e' := fun h => by have := hall v h; omega
        refine Finset.mem_erase.mpr ⟨fun h => hv' (by rw [h]; simp),
          Finset.mem_erase.mpr ⟨fun h => hu' (by rw [h]; simp),
          Finset.mem_filter.mpr ⟨he'E, fun z hz => ?_⟩⟩⟩
        have := hall z hz
        rw [deg_insert_of_not_mem E hmem z] at this
        simpa [show z ≠ u from fun h => hu' (h ▸ hz), show z ≠ v from fun h => hv' (h ▸ hz)] using this
    have hBle : numB (insert s(u, v) E) ≤ numB E - 2 := by
      have hm2 : s(v, w2) ∈ (p2Edges E).erase s(u, w1) := Finset.mem_erase.mpr ⟨hne12.symm, he2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem he1] at hcard
      unfold numB; omega
    have hA_chg := numA_insert_rel E huv hmem
    have hA' : numA (insert s(u, v) E) = numA E := by simp [hdu, hdv, hu1, hv1] at hA_chg; omega
    rcases hst with ⟨_, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ |
      ⟨_, _, hB', hC'⟩ | ⟨_, _, _, hB1, _⟩ | ⟨_, _, hB1, _⟩
    · omega
    · omega
    · omega
    · exact ⟨s(u, v), hnd, hmem, hdeg', hA', hB', hC'⟩
    all_goals omega
  · -- (a, b - 1, c)
    obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < numB E)
    have he1E : e1 ∈ E := (Finset.mem_filter.mp he1).1
    obtain ⟨u, w1, rfl⟩ : ∃ u w1, e1 = s(u, w1) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e1
    have hu1 : deg E u = 1 := (Finset.mem_filter.mp he1).2 u (by simp)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hv1 : deg E v = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    have hv_not_p2 : v ∉ p2Verts E := (Finset.mem_sdiff.mp hv).2
    have huv : u ≠ v := fun h => hv_not_p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, s(u, w1), he1, by simp [h]⟩)
    have hmem : s(u, v) ∉ E := fun h => by
      have hv_in : v ∉ s(u, w1) := fun hv' =>
        hv_not_p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, s(u, w1), he1, hv'⟩)
      have hne_e : s(u, w1) ≠ s(u, v) := fun heq => hv_in (by rw [heq]; simp)
      have h1 : s(u, w1) ∈ E.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨he1E, by simp⟩
      have h2 : s(u, v) ∈ E.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨h, by simp⟩
      have hcard : 2 ≤ deg E u := by
        calc 2 = ({s(u, w1), s(u, v)} : Finset (Sym2 (Fin n))).card := (Finset.card_pair hne_e).symm
          _ ≤ deg E u := Finset.card_le_card (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h1
            · rw [Finset.mem_singleton] at hx; exact hx ▸ h2)
      omega
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    have hdeg' := degOK_insert_of_le_one E hdeg hmem (by omega) (by omega)
    have hst := step_of_insert_edge E hdiag hdeg hnd hmem hdeg'
    have hdu : deg (insert s(u, v) E) u = 2 := by rw [deg_insert_of_not_mem E hmem u]; simp [hu1]
    have hdv : deg (insert s(u, v) E) v = 2 := by rw [deg_insert_of_not_mem E hmem v]; simp [hv1]
    have hp2_eq : p2Edges (insert s(u, v) E) = (p2Edges E).erase s(u, w1) := by
      ext e'
      simp only [p2Edges, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | he'E, hall⟩
        · have := hall u (by simp); omega
        · have hu' : u ∉ e' := fun h => by have := hall u h; omega
          have hv' : v ∉ e' := fun h => by have := hall v h; omega
          refine ⟨fun h => hu' (by rw [h]; simp), he'E, fun z hz => ?_⟩
          have := hall z hz
          rw [deg_insert_of_not_mem E hmem z] at this
          simpa [show z ≠ u from fun h => hu' (h ▸ hz), show z ≠ v from fun h => hv' (h ▸ hz)] using this
      · rintro ⟨hne, he'E, hall⟩
        have hu' : u ∉ e' := fun h => by
          have h1 : s(u, w1) ∈ E.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨he1E, by simp⟩
          have h2 : e' ∈ E.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨he'E, h⟩
          have hcard : 2 ≤ deg E u := by
            calc 2 = ({s(u, w1), e'} : Finset (Sym2 (Fin n))).card := (Finset.card_pair hne.symm).symm
              _ ≤ deg E u := Finset.card_le_card (by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx
                · exact h1
                · rw [Finset.mem_singleton] at hx; exact hx ▸ h2)
          omega
        have hv' : v ∉ e' := fun h =>
          hv_not_p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e', Finset.mem_filter.mpr ⟨he'E, hall⟩, h⟩)
        refine ⟨Or.inr he'E, fun z hz => ?_⟩
        rw [deg_insert_of_not_mem E hmem z]
        simp [show z ≠ u from fun h => hu' (h ▸ hz), show z ≠ v from fun h => hv' (h ▸ hz), hall z hz]
    have hB' : numB (insert s(u, v) E) = numB E - 1 := by
      unfold numB; rw [hp2_eq, Finset.card_erase_of_mem he1]
    have hA_chg := numA_insert_rel E huv hmem
    have hA' : numA (insert s(u, v) E) = numA E := by simp [hdu, hdv, hu1, hv1] at hA_chg; omega
    rcases hst with ⟨_, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ |
      ⟨_, _, hB1, _⟩ | ⟨_, _, _, _, hC'⟩ | ⟨_, _, hB1, _⟩
    · omega
    · omega
    · omega
    · omega
    · exact ⟨s(u, v), hnd, hmem, hdeg', hA', hB', hC'⟩
    · omega
  · -- (a, b, c - 1)
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have hu1 : deg E u = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
    have hu_not_p2 : u ∉ p2Verts E := (Finset.mem_sdiff.mp hu).2
    have hv1 : deg E v = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    have hv_not_p2 : v ∉ p2Verts E := (Finset.mem_sdiff.mp hv).2
    have hmem : s(u, v) ∉ E := fun h => by
      have hp2 : s(u, v) ∈ p2Edges E := Finset.mem_filter.mpr ⟨h, fun z hz => by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
      exact hu_not_p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s(u, v), hp2, by simp⟩)
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    have hdeg' := degOK_insert_of_le_one E hdeg hmem (by omega) (by omega)
    have hst := step_of_insert_edge E hdiag hdeg hnd hmem hdeg'
    have hdu : deg (insert s(u, v) E) u = 2 := by rw [deg_insert_of_not_mem E hmem u]; simp [hu1]
    have hdv : deg (insert s(u, v) E) v = 2 := by rw [deg_insert_of_not_mem E hmem v]; simp [hv1]
    have hsub : p2Edges E ⊆ p2Edges (insert s(u, v) E) := by
      intro e' he'
      have he'E := (Finset.mem_filter.mp he').1
      have hu' : u ∉ e' := fun h => hu_not_p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, e', he', h⟩)
      have hv' : v ∉ e' := fun h => hv_not_p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e', he', h⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem he'E, fun z hz => ?_⟩
      rw [deg_insert_of_not_mem E hmem z]
      simp [show z ≠ u from fun h => hu' (h ▸ hz), show z ≠ v from fun h => hv' (h ▸ hz),
        (Finset.mem_filter.mp he').2 z hz]
    have hBle : numB E ≤ numB (insert s(u, v) E) := Finset.card_le_card hsub
    have hA_chg := numA_insert_rel E huv hmem
    have hA' : numA (insert s(u, v) E) = numA E := by simp [hdu, hdv, hu1, hv1] at hA_chg; omega
    rcases hst with ⟨_, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ | ⟨_, _, hA1, _, _⟩ |
      ⟨_, _, hB1, _⟩ | ⟨_, _, _, hB1, _⟩ | ⟨_, _, hB', hC'⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨s(u, v), hnd, hmem, hdeg', hA', hB', hC'⟩

/-! ### Part 5: Equivalence with `wins k E` and main theorem -/

private theorem wins_iff_not_isP {n : ℕ} : ∀ (k : ℕ) (E : Finset (Sym2 (Fin n))),
    (∀ e ∈ E, ¬ e.IsDiag) → DegOK E → n - E.card ≤ k →
    (wins k E ↔ isP (numA E) (numB E) (numC E) = false) := by
  intro k
  induction k with
  | zero =>
    intro E hdiag hdeg hk
    have hle := card_le_n_of_degOK E hdiag hdeg
    have hEq : E.card = n := by omega
    have hsum := sum_deg_eq_two_mul_card E hdiag
    have hall2 : ∀ v : Fin n, deg E v = 2 := by
      by_contra h
      push Not at h
      obtain ⟨v0, hv0⟩ := h
      have hlt : deg E v0 < 2 := by have := hdeg v0; change deg E v0 ≤ 2 at this; omega
      have hsum_lt : ∑ v : Fin n, deg E v < ∑ _v : Fin n, 2 :=
        Finset.sum_lt_sum (fun v _ => hdeg v) ⟨v0, Finset.mem_univ v0, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    have hA0 : numA E = 0 := by
      unfold numA; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; rw [hall2 v]; omega
    have hD0 : numD1 E = 0 := by
      unfold numD1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; rw [hall2 v]; omega
    have hB0 : numB E = 0 := by
      have := two_mul_numB_le_numD1 E hdiag; omega
    have hC0 : numC E = 0 := by unfold numC; omega
    rw [hA0, hB0, hC0]
    simp [wins, isP, normA, normB, normC, pMask]
  | succ k ih =>
    intro E hdiag hdeg hk
    constructor
    · intro hw
      obtain ⟨e, hnd, hmem, hdeg', hnotw⟩ := hw
      have hdiag' : ∀ e' ∈ insert e E, ¬ e'.IsDiag := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact hnd
        · exact hdiag e' he'
      have hk' : n - (insert e E).card ≤ k := by
        rw [Finset.card_insert_of_notMem hmem]; omega
      have hp' : isP (numA (insert e E)) (numB (insert e E)) (numC (insert e E)) = true := by
        have hiff := ih (insert e E) hdiag' hdeg' hk'
        cases hp : isP (numA (insert e E)) (numB (insert e E)) (numC (insert e E))
        · exact absurd (hiff.mpr hp) hnotw
        · rfl
      cases hp : isP (numA E) (numB E) (numC E)
      · rfl
      · have hst := step_of_insert_edge E hdiag hdeg hnd hmem hdeg'
        have := step_from_isP hp hst
        rw [hp'] at this
        exact absurd this (by decide)
    · intro hfalse
      obtain ⟨a', b', c', hst, hp'⟩ := exists_step_to_isP hfalse
      obtain ⟨e, hnd, hmem, hdeg', hA', hB', hC'⟩ := exists_edge_for_step E hdiag hdeg hst
      have hdiag' : ∀ e' ∈ insert e E, ¬ e'.IsDiag := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact hnd
        · exact hdiag e' he'
      have hk' : n - (insert e E).card ≤ k := by
        rw [Finset.card_insert_of_notMem hmem]; omega
      refine ⟨e, hnd, hmem, hdeg', ?_⟩
      rw [ih (insert e E) hdiag' hdeg' hk', hA', hB', hC', hp']
      decide

private lemma empty_invariants (n : ℕ) :
    numA (∅ : Finset (Sym2 (Fin n))) = n ∧
    numB (∅ : Finset (Sym2 (Fin n))) = 0 ∧
    numC (∅ : Finset (Sym2 (Fin n))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold numA deg; simp
  · unfold numB p2Edges; simp
  · unfold numC numD1 numB p2Edges deg; simp

end Mo260574Proof

theorem OMA.solution : type_of% @OMA.S_mo_260574.main := by
  intro m
  have h1 : ¬ FirstWins (4 * m + 1) := by
    unfold FirstWins
    have hiff := Mo260574Proof.wins_iff_not_isP ((4 * m + 1) * (4 * m + 1))
      (∅ : Finset (Sym2 (Fin (4 * m + 1)))) (by simp) (by intro v; simp)
      (by simp)
    obtain ⟨hA, hB, hC⟩ := Mo260574Proof.empty_invariants (4 * m + 1)
    rw [hiff, hA, hB, hC, Mo260574Proof.isP_4m_add_1 m]
    decide
  have h2 : FirstWins (4 * m + 2) := by
    unfold FirstWins
    have hiff := Mo260574Proof.wins_iff_not_isP ((4 * m + 2) * (4 * m + 2))
      (∅ : Finset (Sym2 (Fin (4 * m + 2)))) (by simp) (by intro v; simp)
      (by simp)
    obtain ⟨hA, hB, hC⟩ := Mo260574Proof.empty_invariants (4 * m + 2)
    rw [hiff, hA, hB, hC]
    exact Mo260574Proof.isP_4m_add_2 m
  exact ⟨h1, h2⟩
