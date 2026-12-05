import OMAStatements.S_mo_315041
import Mathlib

/-!
# Proof of mo-315041 (4-tuples with close sums)

We prove that for any finite family of n 4-tuples v i j in (0, 1], there is a
subset X of Fin n such that at least 3 of the 4 coordinates satisfy
|sum_{i in X} v i j - sum_{i in X^c} v i j| <= 1.

Proof outline:
1. LP vertex reduction: reduce n vectors to at most 4 fractional coordinates
   p in [0, 1]^4 with zero residual sum.
2. Symmetry reduction: by flipping p -> 1 - p (when sum p > 2) and sorting
   p_0 <= p_1 <= p_2 <= p_3, reduce to either sum p <= 1 or 1 <= sum p <= 2.
3. For sum p <= 1, a 5-atom distribution on weights 0 and 1 gives pass
   probability > 1/2 for every v in [0, 1]^4 via Markov's inequality.
4. For 1 <= sum p <= 2, a 29-node binary decision tree partitions the polytope
   into 30 exact half-integer chambers, each equipped with a small integer-weight
   distribution certified by kernel-checked exact sparse Farkas duals,
   coordinate-elimination identities, universal opposite-sign bounds, and a
   3-star weighted lemma.
5. Probabilistic pigeonhole over the 4 rows yields a rounding b with at least
   3 close coordinates.
-/

namespace OMA.Mo315041

/-! ## Part 1: Basic Definitions and Bit Helpers -/

def err4 (b : Fin 4 → Bool) (p v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ((if b i then (1 : ℝ) else 0) - p i) * v i

def natToVec4 (n : Nat) : Fin 4 → Bool :=
  fun d => ((n >>> d.1) &&& 1) == 1

def bitInt (n : Nat) (d : Fin 4) : Int :=
  if ((n >>> d.1) &&& 1) == 1 then 1 else 0

lemma bitInt_eq (n : Nat) (d : Fin 4) :
    ((bitInt n d : Int) : ℝ) = if natToVec4 n d then (1 : ℝ) else 0 := by
  unfold bitInt natToVec4
  split_ifs <;> simp

lemma bitInt_zero_or_one (n : Nat) (d : Fin 4) : bitInt n d = 0 ∨ bitInt n d = 1 := by
  unfold bitInt
  split_ifs <;> simp

lemma bitInt_shift (i d : Fin 4) :
    bitInt (1 <<< i.1) d = if d = i then 1 else 0 := by
  revert i d; decide

lemma bitInt_or_shift (l i d : Fin 4) (h : i ≠ l) :
    bitInt ((1 <<< l.1) ||| (1 <<< i.1)) d =
      (if d = l then 1 else 0) + (if d = i then 1 else 0) := by
  revert l i d h; decide

lemma err4_natToVec4 (n : Nat) (p v : Fin 4 → ℝ) :
    err4 (natToVec4 n) p v = ∑ d : Fin 4, (((bitInt n d : Int) : ℝ) - p d) * v d := by
  unfold err4
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [bitInt_eq]

/-! ## Part 2: Exact Sparse Dual Checker and Soundness -/

abbrev Vec4I := Int × Int × Int × Int
abbrev Halfspace := Vec4I × Int
abbrev Dual := Nat × List (Nat × Nat)

def dot4 (a : Vec4I) (p : Fin 4 → ℝ) : ℝ :=
  (a.1 : ℝ) * p 0 + (a.2.1 : ℝ) * p 1 + (a.2.2.1 : ℝ) * p 2 + (a.2.2.2 : ℝ) * p 3

def hsHolds (hs : List Halfspace) (p : Fin 4 → ℝ) : Prop :=
  ∀ h ∈ hs, dot4 h.1 p ≤ (h.2 : ℝ)

def getHS (hs : List Halfspace) (idx : Nat) : Halfspace :=
  match hs[idx]? with
  | some h => h
  | none => ((0, 0, 0, 0), 0)

lemma getHS_holds {hs : List Halfspace} {p : Fin 4 → ℝ} (hp : hsHolds hs p) (idx : Nat) :
    dot4 (getHS hs idx).1 p ≤ ((getHS hs idx).2 : ℝ) := by
  unfold getHS
  cases h : hs[idx]? with
  | none => simp [dot4]
  | some x => exact hp x (List.mem_of_getElem? h)

def sumDualVec (hs : List Halfspace) (sp : List (Nat × Nat)) : Vec4I × Int :=
  sp.foldl (fun acc (hy : Nat × Nat) =>
    let h := getHS hs hy.1
    let y : Int := (hy.2 : Int)
    ((acc.1.1 + y * h.1.1,
      acc.1.2.1 + y * h.1.2.1,
      acc.1.2.2.1 + y * h.1.2.2.1,
      acc.1.2.2.2 + y * h.1.2.2.2),
     acc.2 + y * h.2)) (((0, 0, 0, 0), 0))

lemma sumDualVec_le {hs : List Halfspace} {p : Fin 4 → ℝ} (hp : hsHolds hs p)
    (sp : List (Nat × Nat)) :
    dot4 (sumDualVec hs sp).1 p ≤ ((sumDualVec hs sp).2 : ℝ) := by
  suffices ∀ (init : Vec4I × Int), dot4 init.1 p ≤ (init.2 : ℝ) →
      dot4 (sp.foldl (fun acc (hy : Nat × Nat) =>
        let h := getHS hs hy.1
        let y : Int := (hy.2 : Int)
        ((acc.1.1 + y * h.1.1,
          acc.1.2.1 + y * h.1.2.1,
          acc.1.2.2.1 + y * h.1.2.2.1,
          acc.1.2.2.2 + y * h.1.2.2.2),
         acc.2 + y * h.2)) init).1 p ≤
      ((sp.foldl (fun acc (hy : Nat × Nat) =>
        let h := getHS hs hy.1
        let y : Int := (hy.2 : Int)
        ((acc.1.1 + y * h.1.1,
          acc.1.2.1 + y * h.1.2.1,
          acc.1.2.2.1 + y * h.1.2.2.1,
          acc.1.2.2.2 + y * h.1.2.2.2),
         acc.2 + y * h.2)) init).2 : ℝ) by
    exact this ((0, 0, 0, 0), 0) (by simp [dot4])
  induction sp with
  | nil => intro init hi; exact hi
  | cons hy tl ih =>
    intro init hi
    apply ih
    have hh := getHS_holds hp hy.1
    have hy0 : (0 : ℝ) ≤ (hy.2 : ℝ) := Nat.cast_nonneg hy.2
    have hmul : (hy.2 : ℝ) * dot4 (getHS hs hy.1).1 p ≤ (hy.2 : ℝ) * ((getHS hs hy.1).2 : ℝ) :=
      mul_le_mul_of_nonneg_left hh hy0
    simp only [dot4] at hi hh hmul ⊢
    push_cast
    linarith only [hi, hmul]

def checkDual (hs : List Halfspace) (K : Vec4I) (rhs : Int) (d : Dual) : Bool :=
  let sc : Int := (d.1 : Int)
  let res := sumDualVec hs d.2
  (0 < d.1) &&
  (res.1.1 == sc * K.1) &&
  (res.1.2.1 == sc * K.2.1) &&
  (res.1.2.2.1 == sc * K.2.2.1) &&
  (res.1.2.2.2 == sc * K.2.2.2) &&
  (res.2 <= sc * rhs)

lemma checkDual_sound {hs : List Halfspace} {p : Fin 4 → ℝ} (hp : hsHolds hs p)
    {K : Vec4I} {rhs : Int} {d : Dual} (hc : checkDual hs K rhs d = true) :
    dot4 K p ≤ (rhs : ℝ) := by
  unfold checkDual at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hpos, h0⟩, h1⟩, h2⟩, h3⟩, hrhs⟩
  have hle := sumDualVec_le hp d.2
  have hsc : (0 : ℝ) < (d.1 : ℝ) := Nat.cast_pos.mpr hpos
  have hdot : dot4 (sumDualVec hs d.2).1 p = (d.1 : ℝ) * dot4 K p := by
    simp only [dot4, h0, h1, h2, h3]
    push_cast
    ring
  have hr : ((sumDualVec hs d.2).2 : ℝ) ≤ (d.1 : ℝ) * (rhs : ℝ) := by
    have : ((sumDualVec hs d.2).2 : ℝ) ≤ (((d.1 : Int) * rhs : Int) : ℝ) := Int.cast_le.mpr hrhs
    push_cast at this
    exact this
  nlinarith only [hle, hsc, hdot, hr]

/-! ## Part 3: Universal Opposite-Sign & Star-3 Impossibility Lemmas -/

def litHolds (p v : Fin 4 → ℝ) (b : Nat) (pos : Bool) : Prop :=
  if pos then (1 : ℝ) / 2 < err4 (natToVec4 b) p v
  else err4 (natToVec4 b) p v < -((1 : ℝ) / 2)

def posDiffSum (b1 b2 : Nat) : Nat :=
  (if bitInt b1 0 > bitInt b2 0 then 1 else 0) +
  (if bitInt b1 1 > bitInt b2 1 then 1 else 0) +
  (if bitInt b1 2 > bitInt b2 2 then 1 else 0) +
  (if bitInt b1 3 > bitInt b2 3 then 1 else 0)

def isUnivOpp (b1 : Nat) (s1 : Bool) (b2 : Nat) (s2 : Bool) : Bool :=
  if s1 && !s2 then posDiffSum b1 b2 <= 1
  else if !s1 && s2 then posDiffSum b2 b1 <= 1
  else false

lemma univOpp_aux {p v : Fin 4 → ℝ} (hv : ∀ d, 0 ≤ v d ∧ v d ≤ 1)
    {b1 b2 : Nat} (hd : posDiffSum b1 b2 ≤ 1)
    (h1 : (1 : ℝ) / 2 < err4 (natToVec4 b1) p v)
    (h2 : err4 (natToVec4 b2) p v < -((1 : ℝ) / 2)) : False := by
  have hdiff : (1 : ℝ) < err4 (natToVec4 b1) p v - err4 (natToVec4 b2) p v := by linarith only [h1, h2]
  rw [err4_natToVec4, err4_natToVec4, ← Finset.sum_sub_distrib] at hdiff
  have hterm : ∀ d : Fin 4,
      (((bitInt b1 d : Int) : ℝ) - p d) * v d - (((bitInt b2 d : Int) : ℝ) - p d) * v d ≤
        (if bitInt b1 d > bitInt b2 d then (1 : ℝ) else 0) := by
    intro d
    have hvd := hv d
    have hEq : (((bitInt b1 d : Int) : ℝ) - p d) * v d - (((bitInt b2 d : Int) : ℝ) - p d) * v d =
        (((bitInt b1 d : Int) : ℝ) - ((bitInt b2 d : Int) : ℝ)) * v d := by ring
    rw [hEq]
    rcases bitInt_zero_or_one b1 d with h1d | h1d <;>
    rcases bitInt_zero_or_one b2 d with h2d | h2d <;>
    simp [h1d, h2d] <;> linarith only [hvd.1, hvd.2]
  have hsum : ∑ d : Fin 4, ((((bitInt b1 d : Int) : ℝ) - p d) * v d -
        (((bitInt b2 d : Int) : ℝ) - p d) * v d) ≤ (posDiffSum b1 b2 : ℝ) := by
    calc ∑ d : Fin 4, _ ≤ ∑ d : Fin 4, (if bitInt b1 d > bitInt b2 d then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun d _ => hterm d
      _ = (posDiffSum b1 b2 : ℝ) := by
          unfold posDiffSum
          rw [Fin.sum_univ_four]
          push_cast
          rfl
  have hdR : (posDiffSum b1 b2 : ℝ) ≤ 1 := by exact_mod_cast hd
  linarith only [hdiff, hsum, hdR]

lemma isUnivOpp_sound {p v : Fin 4 → ℝ} (hv : ∀ d, 0 ≤ v d ∧ v d ≤ 1)
    {b1 : Nat} {s1 : Bool} {b2 : Nat} {s2 : Bool}
    (hu : isUnivOpp b1 s1 b2 s2 = true)
    (h1 : litHolds p v b1 s1) (h2 : litHolds p v b2 s2) : False := by
  unfold isUnivOpp at hu
  cases s1 <;> cases s2 <;> simp at hu
  · exact univOpp_aux hv hu h2 h1
  · exact univOpp_aux hv hu h1 h2

lemma star3_neg_impossible {p v : Fin 4 → ℝ}
    (hp : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hv : ∀ d, 0 ≤ v d ∧ v d ≤ 1)
    (hSlo : 1 ≤ p 0 + p 1 + p 2 + p 3)
    (l : Fin 4) (hpl : p l ≤ 1 / 2) (hShi : p 0 + p 1 + p 2 + p 3 ≤ 3 / 2)
    (hneg : ∀ i : Fin 4, i ≠ l → err4 (natToVec4 (1 <<< i.1)) p v < -(1 / 2)) : False := by
  let S' : ℝ := ∑ i ∈ Finset.univ.erase l, p i
  have hS_eq : S' + p l = p 0 + p 1 + p 2 + p 3 := by
    have := Finset.sum_erase_add Finset.univ (fun i => p i) (Finset.mem_univ l)
    rw [Fin.sum_univ_four] at this
    exact this
  have hS'_pos : 0 < S' := by linarith only [hS_eq, hSlo, hpl]
  have hsum_neg : S' / 2 < ∑ i ∈ Finset.univ.erase l, p i * (-err4 (natToVec4 (1 <<< i.1)) p v) := by
    have h1 : ∀ i ∈ Finset.univ.erase l, p i * (1 / 2) ≤ p i * (-err4 (natToVec4 (1 <<< i.1)) p v) := by
      intro i hi
      have hne : i ≠ l := (Finset.mem_erase.mp hi).1
      have hlt : 1 / 2 < -err4 (natToVec4 (1 <<< i.1)) p v := by linarith only [hneg i hne]
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (hp i).1
    have h2 : ∃ i ∈ Finset.univ.erase l, 0 < p i := by
      by_contra hall
      push Not at hall
      have h0 : S' ≤ 0 := Finset.sum_nonpos hall
      linarith only [hS'_pos, h0]
    rcases h2 with ⟨i0, hi0, hpi0⟩
    have hlt0 : p i0 * (1 / 2) < p i0 * (-err4 (natToVec4 (1 <<< i0.1)) p v) := by
      have hne : i0 ≠ l := (Finset.mem_erase.mp hi0).1
      have hlt : 1 / 2 < -err4 (natToVec4 (1 <<< i0.1)) p v := by linarith only [hneg i0 hne]
      exact mul_lt_mul_of_pos_left hlt hpi0
    have hstrict := Finset.sum_lt_sum h1 ⟨i0, hi0, hlt0⟩
    rw [← Finset.sum_mul] at hstrict
    linarith only [hstrict]
  have herr_i : ∀ i : Fin 4, -err4 (natToVec4 (1 <<< i.1)) p v =
      (∑ d : Fin 4, p d * v d) - v i := by
    intro i
    rw [err4_natToVec4]
    have hsum1 : ∑ d : Fin 4, (((bitInt (1 <<< i.1) d : Int) : ℝ) - p d) * v d =
        (∑ d : Fin 4, ((bitInt (1 <<< i.1) d : Int) : ℝ) * v d) - ∑ d : Fin 4, p d * v d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsum1]
    have hsum2 : ∑ d : Fin 4, ((bitInt (1 <<< i.1) d : Int) : ℝ) * v d = v i := by
      simp_rw [bitInt_shift]
      simp [Finset.sum_ite_eq']
    rw [hsum2]
    ring
  have hcomb : ∑ i ∈ Finset.univ.erase l, p i * (-err4 (natToVec4 (1 <<< i.1)) p v) =
      (S' - 1) * (∑ i ∈ Finset.univ.erase l, p i * v i) + S' * (p l * v l) := by
    simp_rw [herr_i]
    have hsplit : ∑ d : Fin 4, p d * v d = (∑ i ∈ Finset.univ.erase l, p i * v i) + p l * v l :=
      (Finset.sum_erase_add Finset.univ (fun d => p d * v d) (Finset.mem_univ l)).symm
    simp_rw [hsplit, mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hcomb] at hsum_neg
  have h_pv_lo : 0 ≤ ∑ i ∈ Finset.univ.erase l, p i * v i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (hv i).1
  have h_pv_hi : ∑ i ∈ Finset.univ.erase l, p i * v i ≤ S' := by
    calc ∑ i ∈ Finset.univ.erase l, p i * v i ≤ ∑ i ∈ Finset.univ.erase l, p i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (hp i).1
      _ = S' := by simp [S']
  have h_plvl : p l * v l ≤ p l := by nlinarith only [(hp l).1, (hv l).2]
  rcases le_or_gt S' 1 with hS1 | hS1
  · nlinarith only [hsum_neg, h_pv_lo, h_plvl, hS'_pos, hpl, hS1]
  · nlinarith only [hsum_neg, h_pv_hi, h_plvl, hS'_pos, hS_eq, hShi, hS1]

lemma star3_pos_impossible {p v : Fin 4 → ℝ}
    (hp : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hv : ∀ d, 0 ≤ v d ∧ v d ≤ 1)
    (l : Fin 4) (hpl : 1 / 2 ≤ p l) (hSlo : 3 / 2 ≤ p 0 + p 1 + p 2 + p 3)
    (hpos : ∀ i : Fin 4, i ≠ l → (1 / 2) < err4 (natToVec4 ((1 <<< l.1) ||| (1 <<< i.1))) p v) :
    False := by
  let S' : ℝ := ∑ i ∈ Finset.univ.erase l, p i
  have hS_eq : S' + p l = p 0 + p 1 + p 2 + p 3 := by
    have := Finset.sum_erase_add Finset.univ (fun i => p i) (Finset.mem_univ l)
    rw [Fin.sum_univ_four] at this
    exact this
  have hS'_pos : 0 < S' := by linarith only [hS_eq, hSlo, (hp l).2]
  have hsum_pos : S' / 2 < ∑ i ∈ Finset.univ.erase l, p i * err4 (natToVec4 ((1 <<< l.1) ||| (1 <<< i.1))) p v := by
    have h1 : ∀ i ∈ Finset.univ.erase l, p i * (1 / 2) ≤ p i * err4 (natToVec4 ((1 <<< l.1) ||| (1 <<< i.1))) p v := by
      intro i hi
      exact mul_le_mul_of_nonneg_left (le_of_lt (hpos i (Finset.mem_erase.mp hi).1)) (hp i).1
    have h2 : ∃ i ∈ Finset.univ.erase l, 0 < p i := by
      by_contra hall
      push Not at hall
      have h0 : S' ≤ 0 := Finset.sum_nonpos hall
      linarith only [hS'_pos, h0]
    rcases h2 with ⟨i0, hi0, hpi0⟩
    have hlt0 : p i0 * (1 / 2) < p i0 * err4 (natToVec4 ((1 <<< l.1) ||| (1 <<< i0.1))) p v :=
      mul_lt_mul_of_pos_left (hpos i0 (Finset.mem_erase.mp hi0).1) hpi0
    have hstrict := Finset.sum_lt_sum h1 ⟨i0, hi0, hlt0⟩
    rw [← Finset.sum_mul] at hstrict
    linarith only [hstrict]
  have herr_i : ∀ i : Fin 4, i ≠ l →
      err4 (natToVec4 ((1 <<< l.1) ||| (1 <<< i.1))) p v =
      v l + v i - ∑ d : Fin 4, p d * v d := by
    intro i hne
    rw [err4_natToVec4]
    have hsum1 : ∑ d : Fin 4, (((bitInt ((1 <<< l.1) ||| (1 <<< i.1)) d : Int) : ℝ) - p d) * v d =
        (∑ d : Fin 4, ((bitInt ((1 <<< l.1) ||| (1 <<< i.1)) d : Int) : ℝ) * v d) - ∑ d : Fin 4, p d * v d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsum1]
    have hsum2 : ∑ d : Fin 4, ((bitInt ((1 <<< l.1) ||| (1 <<< i.1)) d : Int) : ℝ) * v d = v l + v i := by
      simp_rw [bitInt_or_shift l i _ hne]
      push_cast
      simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum2]
  have hcomb : ∑ i ∈ Finset.univ.erase l, p i * err4 (natToVec4 ((1 <<< l.1) ||| (1 <<< i.1))) p v =
      (1 - S') * (∑ i ∈ Finset.univ.erase l, p i * v i) + S' * ((1 - p l) * v l) := by
    have hrew : ∑ i ∈ Finset.univ.erase l, p i * err4 (natToVec4 ((1 <<< l.1) ||| (1 <<< i.1))) p v =
        ∑ i ∈ Finset.univ.erase l, p i * (v l + v i - ∑ d : Fin 4, p d * v d) :=
      Finset.sum_congr rfl fun i hi => by rw [herr_i i (Finset.mem_erase.mp hi).1]
    rw [hrew]
    have hsplit : ∑ d : Fin 4, p d * v d = (∑ i ∈ Finset.univ.erase l, p i * v i) + p l * v l :=
      (Finset.sum_erase_add Finset.univ (fun d => p d * v d) (Finset.mem_univ l)).symm
    simp_rw [hsplit, mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hcomb] at hsum_pos
  have h_pv_lo : 0 ≤ ∑ i ∈ Finset.univ.erase l, p i * v i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (hv i).1
  have h_pv_hi : ∑ i ∈ Finset.univ.erase l, p i * v i ≤ S' := by
    calc ∑ i ∈ Finset.univ.erase l, p i * v i ≤ ∑ i ∈ Finset.univ.erase l, p i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (hp i).1
      _ = S' := by simp [S']
  have h_plvl : (1 - p l) * v l ≤ 1 - p l := by nlinarith only [(hp l).2, (hv l).2]
  rcases le_or_gt S' 1 with hS1 | hS1
  · nlinarith only [hsum_pos, h_pv_hi, h_plvl, hS'_pos, hS_eq, hSlo, hS1]
  · nlinarith only [hsum_pos, h_pv_lo, h_plvl, hS'_pos, hpl, hS1]

/-! ## Part 4: Affine Forms, Farkas Clause Certificates, and Soundness -/

abbrev Aff4 := Int × Vec4I
abbrev AffVec := Aff4 × Aff4 × Aff4 × Aff4

def evalAff (a : Aff4) (p : Fin 4 → ℝ) : ℝ :=
  (a.1 : ℝ) + dot4 a.2 p

def evalAffVec (a : AffVec) (p v : Fin 4 → ℝ) : ℝ :=
  evalAff a.1 p * v 0 + evalAff a.2.1 p * v 1 + evalAff a.2.2.1 p * v 2 + evalAff a.2.2.2 p * v 3

def addVec4I (a b : Vec4I) : Vec4I :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def scaleVec4I (c : Int) (a : Vec4I) : Vec4I :=
  (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2)

def addAff4 (a b : Aff4) : Aff4 := (a.1 + b.1, addVec4I a.2 b.2)
def scaleAff4 (c : Int) (a : Aff4) : Aff4 := (c * a.1, scaleVec4I c a.2)

def addAffVec (a b : AffVec) : AffVec :=
  (addAff4 a.1 b.1, addAff4 a.2.1 b.2.1, addAff4 a.2.2.1 b.2.2.1, addAff4 a.2.2.2 b.2.2.2)

def scaleAffVec (c : Int) (a : AffVec) : AffVec :=
  (scaleAff4 c a.1, scaleAff4 c a.2.1, scaleAff4 c a.2.2.1, scaleAff4 c a.2.2.2)

def zeroAff4 : Aff4 := (0, (0, 0, 0, 0))
def zeroAffVec : AffVec := (zeroAff4, zeroAff4, zeroAff4, zeroAff4)

def unitVec4I (d : Fin 4) (s : Int) : Vec4I :=
  (if d == 0 then s else 0, if d == 1 then s else 0, if d == 2 then s else 0, if d == 3 then s else 0)

lemma dot4_add (a b : Vec4I) (p : Fin 4 → ℝ) : dot4 (addVec4I a b) p = dot4 a p + dot4 b p := by
  simp only [dot4, addVec4I]; push_cast; ring

lemma dot4_scale (c : Int) (a : Vec4I) (p : Fin 4 → ℝ) : dot4 (scaleVec4I c a) p = (c : ℝ) * dot4 a p := by
  simp only [dot4, scaleVec4I]; push_cast; ring

lemma dot4_unit (d : Fin 4) (s : Int) (p : Fin 4 → ℝ) : dot4 (unitVec4I d s) p = (s : ℝ) * p d := by
  fin_cases d <;> simp [dot4, unitVec4I]

lemma evalAff_add (a b : Aff4) (p : Fin 4 → ℝ) : evalAff (addAff4 a b) p = evalAff a p + evalAff b p := by
  simp only [evalAff, addAff4, dot4_add]; push_cast; ring

lemma evalAff_scale (c : Int) (a : Aff4) (p : Fin 4 → ℝ) : evalAff (scaleAff4 c a) p = (c : ℝ) * evalAff a p := by
  simp only [evalAff, scaleAff4, dot4_scale]; push_cast; ring

lemma evalAffVec_add (a b : AffVec) (p v : Fin 4 → ℝ) :
    evalAffVec (addAffVec a b) p v = evalAffVec a p v + evalAffVec b p v := by
  simp only [evalAffVec, addAffVec, evalAff_add]; ring

lemma evalAffVec_scale (c : Int) (a : AffVec) (p v : Fin 4 → ℝ) :
    evalAffVec (scaleAffVec c a) p v = (c : ℝ) * evalAffVec a p v := by
  simp only [evalAffVec, scaleAffVec, evalAff_scale]; ring

def litAffD (b : Nat) (pos : Bool) (d : Fin 4) : Aff4 :=
  let s : Int := if pos then 1 else -1
  (s * bitInt b d, unitVec4I d (-s))

def litAffVec (b : Nat) (pos : Bool) : AffVec :=
  (litAffD b pos 0, litAffD b pos 1, litAffD b pos 2, litAffD b pos 3)

lemma evalAffVec_litAffVec (b : Nat) (pos : Bool) (p v : Fin 4 → ℝ) :
    evalAffVec (litAffVec b pos) p v = (if pos then (1 : ℝ) else -1) * err4 (natToVec4 b) p v := by
  rw [err4_natToVec4, Fin.sum_univ_four]
  simp only [evalAffVec, litAffVec, litAffD, evalAff, dot4_unit]
  cases pos <;> simp <;> ring

def elimAffD (b1 b2 : Nat) (pos : Bool) (k d : Fin 4) : Aff4 :=
  let s : Int := if pos then 1 else -1
  if d == k then zeroAff4
  else if bitInt b1 d == bitInt b2 d then (s * bitInt b1 d, unitVec4I d (-s))
  else if bitInt b1 d == 1 then (0, addVec4I (unitVec4I k s) (unitVec4I d (-s)))
  else (s, addVec4I (unitVec4I k (-s)) (unitVec4I d (-s)))

def elimAffVec (b1 b2 : Nat) (pos : Bool) (k : Fin 4) : AffVec :=
  (elimAffD b1 b2 pos k 0, elimAffD b1 b2 pos k 1, elimAffD b1 b2 pos k 2, elimAffD b1 b2 pos k 3)

lemma evalAff_elimAffD {b1 b2 : Nat} {pos : Bool} {k : Fin 4}
    (hk1 : bitInt b1 k = 1) (hk2 : bitInt b2 k = 0) (d : Fin 4) (p : Fin 4 → ℝ) :
    evalAff (elimAffD b1 b2 pos k d) p =
      p k * ((if pos then (1 : ℝ) else -1) * (((bitInt b1 d : Int) : ℝ) - p d)) +
      (1 - p k) * ((if pos then (1 : ℝ) else -1) * (((bitInt b2 d : Int) : ℝ) - p d)) := by
  by_cases hdk : d = k
  · subst hdk
    simp [elimAffD, zeroAff4, evalAff, dot4, hk1, hk2]
    cases pos <;> simp <;> ring
  · have hbeq : (d == k) = false := beq_false_of_ne hdk
    rcases bitInt_zero_or_one b1 d with h1 | h1 <;>
    rcases bitInt_zero_or_one b2 d with h2 | h2 <;>
    simp [elimAffD, hbeq, h1, h2, evalAff, dot4_add, dot4_unit] <;>
    (cases pos <;> simp <;> ring)

lemma evalAffVec_elimAffVec {b1 b2 : Nat} {pos : Bool} {k : Fin 4}
    (hk1 : bitInt b1 k = 1) (hk2 : bitInt b2 k = 0) (p v : Fin 4 → ℝ) :
    evalAffVec (elimAffVec b1 b2 pos k) p v =
      p k * ((if pos then (1 : ℝ) else -1) * err4 (natToVec4 b1) p v) +
      (1 - p k) * ((if pos then (1 : ℝ) else -1) * err4 (natToVec4 b2) p v) := by
  rw [err4_natToVec4, err4_natToVec4, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [evalAffVec, elimAffVec, evalAff_elimAffD hk1 hk2]
  ring

inductive Term
  | lit (idx : Nat) (wt : Nat)
  | elim (i j : Nat) (k : Fin 4) (wt : Nat)

inductive ClauseCert
  | star3 (neg : Bool) (l : Fin 4) (d1 d2 : Dual)
  | farkas (terms : List Term) (s0 s1 s2 s3 : Int)
           (sd0 sd1 sd2 sd3 : Option Dual) (mduals : List (Nat × Dual))

structure Clause where
  lits : List (Nat × Bool)
  cert : ClauseCert

def getAtomB (atoms : List (Nat × Nat)) (i : Nat) : Nat :=
  match atoms[i]? with
  | some a => a.1
  | none => 0

def getLit (atoms : List (Nat × Nat)) (lits : List (Nat × Bool)) (idx : Nat) : Option (Nat × Bool) :=
  match lits[idx]? with
  | some (ai, pos) => some (getAtomB atoms ai, pos)
  | none => none

def checkTerm (atoms : List (Nat × Nat)) (lits : List (Nat × Bool)) : Term → Option (Nat × AffVec)
  | .lit idx wt =>
    match getLit atoms lits idx with
    | some (b, pos) => some (wt, litAffVec b pos)
    | none => none
  | .elim i j k wt =>
    match getLit atoms lits i, getLit atoms lits j with
    | some (b1, pos1), some (b2, pos2) =>
      if pos1 == pos2 && bitInt b1 k == 1 && bitInt b2 k == 0 then
        some (wt, elimAffVec b1 b2 pos1 k)
      else none
    | _, _ => none

def sumTerms (atoms : List (Nat × Nat)) (lits : List (Nat × Bool)) : List Term → Option (Nat × AffVec)
  | [] => some (0, zeroAffVec)
  | t :: ts =>
    match checkTerm atoms lits t, sumTerms atoms lits ts with
    | some (w, a), some (W, A) => some (w + W, addAffVec (scaleAffVec (w : Int) a) A)
    | _, _ => none

lemma sumTerms_gt {atoms : List (Nat × Nat)} {lits : List (Nat × Bool)}
    {p v : Fin 4 → ℝ} (hp : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hl : ∀ x ∈ lits, litHolds p v (getAtomB atoms x.1) x.2)
    (ts : List Term) {L : Nat} {A : AffVec}
    (hs : sumTerms atoms lits ts = some (L, A)) :
    (L : ℝ) / 2 ≤ evalAffVec A p v ∧ (0 < L → (L : ℝ) / 2 < evalAffVec A p v) := by
  induction ts generalizing L A with
  | nil =>
    simp [sumTerms] at hs
    rcases hs with ⟨rfl, rfl⟩
    simp [evalAffVec, zeroAffVec, zeroAff4, evalAff, dot4]
  | cons t tl ih =>
    simp only [sumTerms] at hs
    cases hct : checkTerm atoms lits t with
    | none => simp [hct] at hs
    | some wa =>
      cases hst : sumTerms atoms lits tl with
      | none => simp [hct, hst] at hs
      | some WA =>
        simp [hct, hst] at hs
        rcases hs with ⟨rfl, rfl⟩
        rcases ih hst with ⟨ih_le, ih_lt⟩
        have hwa : (1 : ℝ) / 2 < evalAffVec wa.2 p v := by
          cases t with
          | lit idx wt =>
            simp only [checkTerm, getLit] at hct
            cases hgi : lits[idx]? with
            | none => simp [hgi] at hct
            | some x =>
              rcases x with ⟨ai, pos⟩
              simp [hgi] at hct
              rcases hct with ⟨rfl, rfl⟩
              have hx := hl (ai, pos) (List.mem_of_getElem? hgi)
              rw [evalAffVec_litAffVec]
              unfold litHolds at hx
              cases pos <;> simp at hx ⊢ <;> linarith only [hx]
          | elim i j k wt =>
            simp only [checkTerm, getLit] at hct
            cases hgi : lits[i]? with
            | none => simp [hgi] at hct
            | some x1 =>
              cases hgj : lits[j]? with
              | none => simp [hgi, hgj] at hct
              | some x2 =>
                rcases x1 with ⟨ai1, pos1⟩
                rcases x2 with ⟨ai2, pos2⟩
                simp [hgi, hgj] at hct
                rcases hct with ⟨⟨⟨hpos, hk1⟩, hk2⟩, hwa_eq⟩
                rcases hwa_eq with rfl
                have hx1 := hl (ai1, pos1) (List.mem_of_getElem? hgi)
                have hx2 := hl (ai2, pos2) (List.mem_of_getElem? hgj)
                rw [evalAffVec_elimAffVec hk1 hk2]
                subst hpos
                have h1 : (1 : ℝ) / 2 < (if pos1 then (1 : ℝ) else -1) * err4 (natToVec4 (getAtomB atoms ai1)) p v := by
                  unfold litHolds at hx1; cases pos1 <;> simp at hx1 ⊢ <;> linarith only [hx1]
                have h2 : (1 : ℝ) / 2 < (if pos1 then (1 : ℝ) else -1) * err4 (natToVec4 (getAtomB atoms ai2)) p v := by
                  unfold litHolds at hx2; cases pos1 <;> simp at hx2 ⊢ <;> linarith only [hx2]
                by_cases hpk : p k = 0
                · rw [hpk]; linarith only [h2]
                · have hpk' : 0 < p k := lt_of_le_of_ne (hp k).1 (Ne.symm hpk)
                  nlinarith only [h1, h2, hpk', (hp k).2]
        rw [evalAffVec_add, evalAffVec_scale]
        have hw0 : (0 : ℝ) ≤ (wa.1 : ℝ) := Nat.cast_nonneg wa.1
        push_cast
        constructor
        · nlinarith only [hwa, ih_le, hw0]
        · intro hpos
          by_cases hw : 0 < wa.1
          · have hw' : (0 : ℝ) < (wa.1 : ℝ) := Nat.cast_pos.mpr hw
            nlinarith only [hwa, ih_le, hw']
          · have hW : 0 < WA.1 := by omega
            have := ih_lt hW
            nlinarith only [hwa, this, hw0]

def checkSignDual (hs : List Halfspace) (a : Aff4) (s : Int) (od : Option Dual) : Bool :=
  if s == -1 then
    match od with
    | some d => checkDual hs (scaleVec4I 2 a.2) (-2 * a.1) d
    | none => false
  else if s == 1 then
    match od with
    | some d => checkDual hs (scaleVec4I (-2) a.2) (2 * a.1) d
    | none => false
  else s == 0

lemma checkSignDual_sound {hs : List Halfspace} {p : Fin 4 → ℝ} (hp : hsHolds hs p)
    {a : Aff4} {s : Int} {od : Option Dual} (hc : checkSignDual hs a s od = true) :
    (s = -1 → evalAff a p ≤ 0) ∧ (s = 1 → 0 ≤ evalAff a p) := by
  unfold checkSignDual at hc
  split_ifs at hc with h1 h2
  · cases od with
    | none => simp at hc
    | some d =>
      have hd := checkDual_sound hp hc
      rw [dot4_scale] at hd
      have h1' : s = -1 := by simpa using h1
      constructor
      · intro _; simp only [evalAff]; push_cast at hd; linarith only [hd]
      · intro h; omega
  · cases od with
    | none => simp at hc
    | some d =>
      have hd := checkDual_sound hp hc
      rw [dot4_scale] at hd
      have h2' : s = 1 := by simpa using h2
      constructor
      · intro h; omega
      · intro _; simp only [evalAff]; push_cast at hd; linarith only [hd]
  · have h0 : s = 0 := by simpa using hc
    constructor <;> (intro h; omega)

def maskAff (A : AffVec) (mask : Nat) : Aff4 :=
  let a0 := if (mask &&& 1) == 1 then A.1 else zeroAff4
  let a1 := if ((mask >>> 1) &&& 1) == 1 then A.2.1 else zeroAff4
  let a2 := if ((mask >>> 2) &&& 1) == 1 then A.2.2.1 else zeroAff4
  let a3 := if ((mask >>> 3) &&& 1) == 1 then A.2.2.2 else zeroAff4
  addAff4 (addAff4 a0 a1) (addAff4 a2 a3)

def maskConsistent (mask : Nat) (s0 s1 s2 s3 : Int) : Bool :=
  let b0 := (mask &&& 1) == 1
  let b1 := ((mask >>> 1) &&& 1) == 1
  let b2 := ((mask >>> 2) &&& 1) == 1
  let b3 := ((mask >>> 3) &&& 1) == 1
  (s0 != -1 || !b0) && (s0 != 1 || b0) &&
  (s1 != -1 || !b1) && (s1 != 1 || b1) &&
  (s2 != -1 || !b2) && (s2 != 1 || b2) &&
  (s3 != -1 || !b3) && (s3 != 1 || b3)

def lookupMask (mduals : List (Nat × Dual)) (mask : Nat) : Option Dual :=
  match mduals.find? (fun x => x.1 == mask) with
  | some x => some x.2
  | none => none

def checkAllMasks (hs : List Halfspace) (A : AffVec) (L : Nat) (s0 s1 s2 s3 : Int)
    (mduals : List (Nat × Dual)) : Bool :=
  (List.range 16).all fun mask =>
    if maskConsistent mask s0 s1 s2 s3 then
      match lookupMask mduals mask with
      | some d =>
        let ma := maskAff A mask
        checkDual hs (scaleVec4I 2 ma.2) ((L : Int) - 2 * ma.1) d
      | none => false
    else true

def hasLit (atoms : List (Nat × Nat)) (lits : List (Nat × Bool)) (b : Nat) (pos : Bool) : Bool :=
  lits.any (fun x => getAtomB atoms x.1 == b && x.2 == pos)

lemma hasLit_sound {atoms : List (Nat × Nat)} {lits : List (Nat × Bool)} {p v : Fin 4 → ℝ}
    (hl : ∀ x ∈ lits, litHolds p v (getAtomB atoms x.1) x.2)
    {b : Nat} {pos : Bool} (h : hasLit atoms lits b pos = true) :
    litHolds p v b pos := by
  unfold hasLit at h
  rw [List.any_eq_true] at h
  rcases h with ⟨x, hx, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨hb, hp⟩
  rw [← hb, ← hp]
  exact hl x hx

def checkClause (hs : List Halfspace) (atoms : List (Nat × Nat)) (cl : Clause) : Bool :=
  match cl.cert with
  | .star3 neg l d1 d2 =>
    if neg then
      checkDual hs (unitVec4I l 2) 1 d1 &&
      checkDual hs (2, 2, 2, 2) 3 d2 &&
      ([0, 1, 2, 3] : List (Fin 4)).all (fun i =>
        i == l || hasLit atoms cl.lits (1 <<< i.1) false)
    else
      checkDual hs (unitVec4I l (-2)) (-1) d1 &&
      checkDual hs (-2, -2, -2, -2) (-3) d2 &&
      ([0, 1, 2, 3] : List (Fin 4)).all (fun i =>
        i == l || hasLit atoms cl.lits ((1 <<< l.1) ||| (1 <<< i.1)) true)
  | .farkas terms s0 s1 s2 s3 sd0 sd1 sd2 sd3 mduals =>
    match sumTerms atoms cl.lits terms with
    | none => false
    | some (L, A) =>
      (0 < L) &&
      checkSignDual hs A.1 s0 sd0 &&
      checkSignDual hs A.2.1 s1 sd1 &&
      checkSignDual hs A.2.2.1 s2 sd2 &&
      checkSignDual hs A.2.2.2 s3 sd3 &&
      checkAllMasks hs A L s0 s1 s2 s3 mduals

lemma evalAff_mul_le_ite {a : Aff4} {s : Int} {p : Fin 4 → ℝ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hsneg : s = -1 → evalAff a p ≤ 0) (hspos : s = 1 → 0 ≤ evalAff a p)
    (b : Bool)
    (hb : b = if s == -1 then false else if s == 1 then true else decide (0 ≤ evalAff a p)) :
    evalAff a p * x ≤ (if b then evalAff a p else 0) := by
  subst hb
  by_cases h1 : s = -1
  · subst h1
    have hle := hsneg rfl
    simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    nlinarith only [hle, hx0]
  · by_cases h2 : s = 1
    · subst h2
      have hge := hspos rfl
      simp only [beq_self_eq_true, ↓reduceIte]
      have hne : ((1 : Int) == -1) = false := by decide
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      nlinarith only [hge, hx1]
    · have h1b : (s == -1) = false := beq_false_of_ne h1
      have h2b : (s == 1) = false := beq_false_of_ne h2
      simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : 0 ≤ evalAff a p
      · simp only [decide_eq_true h3, ↓reduceIte]
        nlinarith only [h3, hx1]
      · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
        nlinarith only [h3, hx0]

lemma mask4_props (b0 b1 b2 b3 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
    m < 16 ∧ ((m &&& 1) == 1) = b0 ∧ (((m >>> 1) &&& 1) == 1) = b1 ∧
    (((m >>> 2) &&& 1) == 1) = b2 ∧ (((m >>> 3) &&& 1) == 1) = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

open Classical in
lemma checkClause_sound {hs : List Halfspace} {atoms : List (Nat × Nat)} {cl : Clause}
    {p v : Fin 4 → ℝ}
    (hp01 : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hSlo : 1 ≤ p 0 + p 1 + p 2 + p 3)
    (hv : ∀ d, 0 ≤ v d ∧ v d ≤ 1)
    (hhs : hsHolds hs p)
    (hc : checkClause hs atoms cl = true)
    (hl : ∀ x ∈ cl.lits, litHolds p v (getAtomB atoms x.1) x.2) : False := by
  cases hcert : cl.cert with
  | star3 neg l d1 d2 =>
    simp only [checkClause, hcert] at hc
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hc
      rcases hc with ⟨⟨hd1, hd2⟩, hreq⟩
      have hp1 := checkDual_sound hhs hd1
      have hp2 := checkDual_sound hhs hd2
      rw [dot4_unit] at hp1
      simp only [dot4] at hp2
      have hpl : 1 / 2 ≤ p l := by push_cast at hp1; linarith only [hp1]
      have hS : 3 / 2 ≤ p 0 + p 1 + p 2 + p 3 := by push_cast at hp2; linarith only [hp2]
      refine star3_pos_impossible hp01 hv l hpl hS fun i hne => ?_
      have hi_mem : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases i <;> simp
      have hri := hreq i hi_mem
      have hbeq : (i == l) = false := beq_false_of_ne hne
      simp [hbeq] at hri
      have := hasLit_sound hl hri
      simpa [litHolds] using this
    · simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hc
      rcases hc with ⟨⟨hd1, hd2⟩, hreq⟩
      have hp1 := checkDual_sound hhs hd1
      have hp2 := checkDual_sound hhs hd2
      rw [dot4_unit] at hp1
      simp only [dot4] at hp2
      have hpl : p l ≤ 1 / 2 := by push_cast at hp1; linarith only [hp1]
      have hS : p 0 + p 1 + p 2 + p 3 ≤ 3 / 2 := by push_cast at hp2; linarith only [hp2]
      refine star3_neg_impossible hp01 hv hSlo l hpl hS fun i hne => ?_
      have hi_mem : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases i <;> simp
      have hri := hreq i hi_mem
      have hbeq : (i == l) = false := beq_false_of_ne hne
      simp [hbeq] at hri
      have := hasLit_sound hl hri
      simpa [litHolds] using this
  | farkas terms s0 s1 s2 s3 sd0 sd1 sd2 sd3 mduals =>
    simp only [checkClause, hcert] at hc
    cases hst : sumTerms atoms cl.lits terms with
    | none => simp [hst] at hc
    | some LA =>
      rcases LA with ⟨L, A⟩
      simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨hLpos, hsd0⟩, hsd1⟩, hsd2⟩, hsd3⟩, hmasks⟩
      have hgt := (sumTerms_gt hp01 hl terms hst).2 hLpos
      rcases checkSignDual_sound hhs hsd0 with ⟨hs0n, hs0p⟩
      rcases checkSignDual_sound hhs hsd1 with ⟨hs1n, hs1p⟩
      rcases checkSignDual_sound hhs hsd2 with ⟨hs2n, hs2p⟩
      rcases checkSignDual_sound hhs hsd3 with ⟨hs3n, hs3p⟩
      let b0 : Bool := if s0 == -1 then false else if s0 == 1 then true else decide (0 ≤ evalAff A.1 p)
      let b1 : Bool := if s1 == -1 then false else if s1 == 1 then true else decide (0 ≤ evalAff A.2.1 p)
      let b2 : Bool := if s2 == -1 then false else if s2 == 1 then true else decide (0 ≤ evalAff A.2.2.1 p)
      let b3 : Bool := if s3 == -1 then false else if s3 == 1 then true else decide (0 ≤ evalAff A.2.2.2 p)
      let mask : Nat := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
      have ⟨hm_lt, hm_b0, hm_b1, hm_b2, hm_b3⟩ := mask4_props b0 b1 b2 b3
      have hm_cons : maskConsistent mask s0 s1 s2 s3 = true := by
        unfold maskConsistent
        rw [hm_b0, hm_b1, hm_b2, hm_b3]
        have hok : ∀ (s : Int) (b : Bool) (c : Bool),
            b = (if s == -1 then false else if s == 1 then true else c) →
            ((s != -1 || !b) && (s != 1 || b)) = true := by
          intro s b c hb; subst hb
          by_cases h1 : s = -1
          · subst h1; simp
          · by_cases h2 : s = 1
            · subst h2; simp
            · simp [h1, h2]
        have h0 := hok s0 b0 (decide (0 ≤ evalAff A.1 p)) rfl
        have h1 := hok s1 b1 (decide (0 ≤ evalAff A.2.1 p)) rfl
        have h2 := hok s2 b2 (decide (0 ≤ evalAff A.2.2.1 p)) rfl
        have h3 := hok s3 b3 (decide (0 ≤ evalAff A.2.2.2 p)) rfl
        simp only [Bool.and_eq_true] at h0 h1 h2 h3 ⊢
        exact ⟨⟨⟨⟨⟨⟨⟨h0.1, h0.2⟩, h1.1⟩, h1.2⟩, h2.1⟩, h2.2⟩, h3.1⟩, h3.2⟩
      unfold checkAllMasks at hmasks
      rw [List.all_eq_true] at hmasks
      have hmd := hmasks mask (List.mem_range.mpr hm_lt)
      simp only [hm_cons, ↓reduceIte] at hmd
      cases hlk : lookupMask mduals mask with
      | none => simp [hlk] at hmd
      | some d =>
        simp only [hlk] at hmd
        have hdle := checkDual_sound hhs hmd
        rw [dot4_scale] at hdle
        have hma : evalAff (maskAff A mask) p =
            (if b0 then evalAff A.1 p else 0) + (if b1 then evalAff A.2.1 p else 0) +
            (if b2 then evalAff A.2.2.1 p else 0) + (if b3 then evalAff A.2.2.2 p else 0) := by
          unfold maskAff
          rw [hm_b0, hm_b1, hm_b2, hm_b3]
          simp only [evalAff_add]
          have hz : evalAff zeroAff4 p = 0 := by simp [evalAff, zeroAff4, dot4]
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [hz] <;> ring
        have h2ma : 2 * evalAff (maskAff A mask) p ≤ (L : ℝ) := by
          simp only [evalAff] at hdle ⊢
          push_cast at hdle
          linarith only [hdle]
        have hle0 := evalAff_mul_le_ite (hv 0).1 (hv 0).2 hs0n hs0p b0 rfl
        have hle1 := evalAff_mul_le_ite (hv 1).1 (hv 1).2 hs1n hs1p b1 rfl
        have hle2 := evalAff_mul_le_ite (hv 2).1 (hv 2).2 hs2n hs2p b2 rfl
        have hle3 := evalAff_mul_le_ite (hv 3).1 (hv 3).2 hs3n hs3p b3 rfl
        have hsum_le : evalAffVec A p v ≤ evalAff (maskAff A mask) p := by
          rw [hma]; unfold evalAffVec
          linarith only [hle0, hle1, hle2, hle3]
        linarith only [hgt, hsum_le, h2ma]

/-! ## Part 5: Chamber DFS Checker and Soundness -/

structure Chamber where
  id : Nat
  hs : List Halfspace
  atoms : List (Nat × Nat)
  W : Nat
  clauses : List Clause

def isBlocked (atoms : List (Nat × Nat)) (clauses : List Clause) (active : List (Nat × Bool)) : Bool :=
  active.any (fun x => active.any (fun y =>
    isUnivOpp (getAtomB atoms x.1) x.2 (getAtomB atoms y.1) y.2)) ||
  clauses.any (fun cl => cl.lits.all (fun x => active.contains x))

lemma isBlocked_false_of_holds {hs : List Halfspace} {atoms : List (Nat × Nat)}
    {clauses : List Clause} {p v : Fin 4 → ℝ}
    (hp01 : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hSlo : 1 ≤ p 0 + p 1 + p 2 + p 3)
    (hv : ∀ d, 0 ≤ v d ∧ v d ≤ 1)
    (hhs : hsHolds hs p)
    (hcl : clauses.all (fun cl => checkClause hs atoms cl) = true)
    {active : List (Nat × Bool)}
    (hact : ∀ x ∈ active, litHolds p v (getAtomB atoms x.1) x.2) :
    isBlocked atoms clauses active = false := by
  by_contra h
  have htrue : isBlocked atoms clauses active = true := by
    cases hb : isBlocked atoms clauses active <;> simp_all
  unfold isBlocked at htrue
  rw [Bool.or_eq_true] at htrue
  rcases htrue with hopp | hclhit
  · rw [List.any_eq_true] at hopp
    rcases hopp with ⟨x, hx, hy⟩
    rw [List.any_eq_true] at hy
    rcases hy with ⟨y, hy, hu⟩
    exact isUnivOpp_sound hv hu (hact x hx) (hact y hy)
  · rw [List.any_eq_true] at hclhit
    rcases hclhit with ⟨cl, hclm, hall⟩
    rw [List.all_eq_true] at hcl hall
    refine checkClause_sound hp01 hSlo hv hhs (hcl cl hclm) fun x hx => ?_
    have hmem : x ∈ active := List.contains_iff_mem.mp (hall x hx)
    exact hact x hmem

def checkDFS (atoms : List (Nat × Nat)) (W : Nat) (clauses : List Clause)
    (idx : Nat) : List (Nat × Nat) → List (Nat × Bool) → Nat → Bool
  | rem, active, fw =>
    if 2 * (fw + rem.foldl (fun acc a => acc + a.2) 0) < W then true
    else if W <= 2 * fw then isBlocked atoms clauses active
    else
      match rem with
      | [] => false
      | (_, wt) :: rest =>
        let actP := (idx, true) :: active
        let actN := (idx, false) :: active
        (isBlocked atoms clauses actP || checkDFS atoms W clauses (idx + 1) rest actP (fw + wt)) &&
        (isBlocked atoms clauses actN || checkDFS atoms W clauses (idx + 1) rest actN (fw + wt)) &&
        checkDFS atoms W clauses (idx + 1) rest active fw

noncomputable def failWeightList (rem : List (Nat × Nat)) (p v : Fin 4 → ℝ) : Nat :=
  rem.foldl (fun acc a =>
    acc + if |err4 (natToVec4 a.1) p v| ≤ (1 : ℝ) / 2 then 0 else a.2) 0

lemma foldl_add_init {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

lemma failWeightList_le (rem : List (Nat × Nat)) (p v : Fin 4 → ℝ) :
    failWeightList rem p v ≤ rem.foldl (fun acc a => acc + a.2) 0 := by
  unfold failWeightList
  induction rem with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init tl, foldl_add_init tl (fun x => x.2)]
    split_ifs <;> omega

lemma failWeightList_cons (a : Nat × Nat) (rest : List (Nat × Nat)) (p v : Fin 4 → ℝ) :
    failWeightList (a :: rest) p v =
      (if |err4 (natToVec4 a.1) p v| ≤ (1 : ℝ) / 2 then 0 else a.2) +
      failWeightList rest p v := by
  unfold failWeightList
  simp only [List.foldl_cons, Nat.zero_add]
  rw [foldl_add_init rest]

lemma drop_eq_cons_getAtomB {atoms : List (Nat × Nat)} {idx b wt} {rest : List (Nat × Nat)}
    (hrem : atoms.drop idx = (b, wt) :: rest) :
    getAtomB atoms idx = b ∧ atoms.drop (idx + 1) = rest := by
  have hlt : idx < atoms.length := by
    by_contra hge
    have : atoms.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
    rw [this] at hrem
    cases hrem
  have hcons := List.drop_eq_getElem_cons hlt
  rw [hcons] at hrem
  injection hrem with hhd htl
  constructor
  · unfold getAtomB
    rw [List.getElem?_eq_getElem hlt, hhd]
  · exact htl

lemma checkDFS_sound {hs : List Halfspace} {atoms : List (Nat × Nat)} {W : Nat}
    {clauses : List Clause} {p v : Fin 4 → ℝ}
    (hp01 : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hSlo : 1 ≤ p 0 + p 1 + p 2 + p 3)
    (hv : ∀ d, 0 ≤ v d ∧ v d ≤ 1)
    (hhs : hsHolds hs p)
    (hcl : clauses.all (fun cl => checkClause hs atoms cl) = true)
    (rem : List (Nat × Nat)) :
    ∀ (idx : Nat) (active : List (Nat × Bool)) (fw : Nat),
      atoms.drop idx = rem →
      (∀ x ∈ active, litHolds p v (getAtomB atoms x.1) x.2) →
      checkDFS atoms W clauses idx rem active fw = true →
      2 * (fw + failWeightList rem p v) < W := by
  induction rem with
  | nil =>
    intro idx active fw _ hact hdfs
    unfold checkDFS at hdfs
    split_ifs at hdfs with h1 h2
    · simp only [failWeightList, List.foldl_nil]
      simp only [List.foldl_nil] at h1
      omega
    · have hnb := isBlocked_false_of_holds hp01 hSlo hv hhs hcl hact
      rw [hnb] at hdfs
      simp at hdfs
  | cons aw rest ih =>
    rcases aw with ⟨b, wt⟩
    intro idx active fw hrem hact hdfs
    unfold checkDFS at hdfs
    split_ifs at hdfs with h1 h2
    · have hle := failWeightList_le ((b, wt) :: rest) p v
      omega
    · have hnb := isBlocked_false_of_holds hp01 hSlo hv hhs hcl hact
      rw [hnb] at hdfs
      simp at hdfs
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hdfs
      rcases hdfs with ⟨⟨hP, hN⟩, h0⟩
      rcases drop_eq_cons_getAtomB hrem with ⟨hgetB, hdrop_next⟩
      rw [failWeightList_cons]
      by_cases hclose : |err4 (natToVec4 b) p v| ≤ (1 : ℝ) / 2
      · simp only [hclose, ↓reduceIte, Nat.zero_add]
        exact ih (idx + 1) active fw hdrop_next hact h0
      · simp only [hclose, ↓reduceIte]
        have hgt : (1 : ℝ) / 2 < |err4 (natToVec4 b) p v| := lt_of_not_ge hclose
        rw [lt_abs] at hgt
        rcases hgt with hpos | hneg
        · have hactP : ∀ x ∈ ((idx, true) :: active), litHolds p v (getAtomB atoms x.1) x.2 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxm
            · simpa [litHolds, hgetB] using hpos
            · exact hact x hxm
          have hnb := isBlocked_false_of_holds hp01 hSlo hv hhs hcl hactP
          rcases hP with hbl | hrec
          · rw [hnb] at hbl; simp at hbl
          · have hih := ih (idx + 1) ((idx, true) :: active) (fw + wt) hdrop_next hactP hrec
            omega
        · have hactN : ∀ x ∈ ((idx, false) :: active), litHolds p v (getAtomB atoms x.1) x.2 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxm
            · simp only [litHolds, Bool.false_eq_true, ↓reduceIte, hgetB]
              linarith only [hneg]
            · exact hact x hxm
          have hnb := isBlocked_false_of_holds hp01 hSlo hv hhs hcl hactN
          rcases hN with hbl | hrec
          · rw [hnb] at hbl; simp at hbl
          · have hih := ih (idx + 1) ((idx, false) :: active) (fw + wt) hdrop_next hactN hrec
            omega

def checkChamber (ch : Chamber) : Bool :=
  (0 < ch.W) &&
  (ch.W == ch.atoms.foldl (fun acc a => acc + a.2) 0) &&
  ch.clauses.all (fun cl => checkClause ch.hs ch.atoms cl) &&
  checkDFS ch.atoms ch.W ch.clauses 0 ch.atoms [] 0

/-- Distribution on `Fin 4 → Bool` induced by a chamber's weighted atom list. -/
def chamberDist (atoms : List (Nat × Nat)) (b : Fin 4 → Bool) : ℝ :=
  (atoms.foldl (fun acc a => acc + if natToVec4 a.1 = b then a.2 else 0) 0 : Nat)

lemma sum_chamberDist_filter (atoms : List (Nat × Nat)) (P : (Fin 4 → Bool) → Prop) [DecidablePred P] :
    ∑ b ∈ Finset.univ.filter P, chamberDist atoms b =
      (atoms.foldl (fun acc a => acc + if P (natToVec4 a.1) then a.2 else 0) 0 : Nat) := by
  induction atoms with
  | nil => simp [chamberDist]
  | cons a tl ih =>
    have hstep : ∀ b : Fin 4 → Bool,
        chamberDist (a :: tl) b =
          ((if natToVec4 a.1 = b then a.2 else 0 : Nat) : ℝ) + chamberDist tl b := by
      intro b
      unfold chamberDist
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init tl (fun x => if natToVec4 x.1 = b then x.2 else 0)]
      push_cast
      rfl
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    simp only [List.foldl_cons, Nat.zero_add]
    have hfold := foldl_add_init tl (fun x => if P (natToVec4 x.1) then x.2 else 0)
      (if P (natToVec4 a.1) then a.2 else 0)
    rw [hfold]
    push_cast
    congr 1
    rw [Finset.sum_filter]
    have hsum : ∑ b : Fin 4 → Bool, (if P b then (if natToVec4 a.1 = b then (a.2 : ℝ) else 0) else 0) =
        if P (natToVec4 a.1) then (a.2 : ℝ) else 0 := by
      have hrew : ∀ b : Fin 4 → Bool,
          (if P b then (if natToVec4 a.1 = b then (a.2 : ℝ) else 0) else 0) =
          if b = natToVec4 a.1 then (if P (natToVec4 a.1) then (a.2 : ℝ) else 0) else 0 := by
        intro b
        by_cases h : b = natToVec4 a.1
        · subst h; simp
        · have h' : natToVec4 a.1 ≠ b := Ne.symm h
          simp [h, h']
      simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hsum

lemma sum_chamberDist_univ (atoms : List (Nat × Nat)) :
    ∑ b : Fin 4 → Bool, chamberDist atoms b =
      (atoms.foldl (fun acc a => acc + a.2) 0 : Nat) := by
  have := sum_chamberDist_filter atoms (fun _ => True)
  simpa using this

lemma foldl_pass_add_fail (atoms : List (Nat × Nat)) (p v : Fin 4 → ℝ) :
    atoms.foldl (fun acc a => acc + if |err4 (natToVec4 a.1) p v| ≤ (1 : ℝ) / 2 then a.2 else 0) 0 +
    failWeightList atoms p v =
      atoms.foldl (fun acc a => acc + a.2) 0 := by
  unfold failWeightList
  induction atoms with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init tl (fun x => if |err4 (natToVec4 x.1) p v| ≤ (1 : ℝ) / 2 then x.2 else 0),
        foldl_add_init tl (fun x => if |err4 (natToVec4 x.1) p v| ≤ (1 : ℝ) / 2 then 0 else x.2),
        foldl_add_init tl (fun x => x.2)]
    split_ifs <;> omega

def GoodDist (p : Fin 4 → ℝ) (μ : (Fin 4 → Bool) → ℝ) : Prop :=
  (∀ b, 0 ≤ μ b) ∧ (0 < ∑ b, μ b) ∧
  ∀ v : Fin 4 → ℝ, (∀ d, 0 ≤ v d ∧ v d ≤ 1) →
    ∑ b, μ b < 2 * ∑ b ∈ Finset.univ.filter (fun b => |err4 b p v| ≤ (1 : ℝ) / 2), μ b

lemma checkChamber_sound {ch : Chamber} {p : Fin 4 → ℝ}
    (hp01 : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hSlo : 1 ≤ p 0 + p 1 + p 2 + p 3)
    (hhs : hsHolds ch.hs p)
    (hc : checkChamber ch = true) :
    GoodDist p (chamberDist ch.atoms) := by
  unfold checkChamber at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨hWpos, hWeq⟩, hcl⟩, hdfs⟩
  refine ⟨fun b => Nat.cast_nonneg _, ?_, ?_⟩
  · rw [sum_chamberDist_univ, ← hWeq]
    exact Nat.cast_pos.mpr hWpos
  · intro v hv
    rw [sum_chamberDist_univ, sum_chamberDist_filter]
    have hfail := checkDFS_sound hp01 hSlo hv hhs hcl ch.atoms 0 [] 0 rfl (fun _ h => by simp at h) hdfs
    simp only [Nat.zero_add] at hfail
    have hpf := foldl_pass_add_fail ch.atoms p v
    have hnat : ch.atoms.foldl (fun acc a => acc + a.2) 0 <
        2 * ch.atoms.foldl (fun acc a => acc + if |err4 (natToVec4 a.1) p v| ≤ (1 : ℝ) / 2 then a.2 else 0) 0 := by
      omega
    exact_mod_cast hnat

/-! ## Part 6: Decision Tree Soundness -/

inductive DTree
  | leaf (id : Nat)
  | node (cutIdx : Nat) (l r : DTree)

def negHS (h : Halfspace) : Halfspace :=
  ((-h.1.1, -h.1.2.1, -h.1.2.2.1, -h.1.2.2.2), -h.2)

lemma dot4_neg (a : Vec4I) (p : Fin 4 → ℝ) :
    dot4 (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2) p = -dot4 a p := by
  simp only [dot4]; push_cast; ring

def checkTree (cuts : List Halfspace) (chambers : List Chamber)
    (acc : List Halfspace) : DTree → Bool
  | .leaf id =>
    match chambers[id]? with
    | some ch => ch.hs == acc
    | none => false
  | .node ci l r =>
    match cuts[ci]? with
    | some h =>
      checkTree cuts chambers (acc ++ [h]) l &&
      checkTree cuts chambers (acc ++ [negHS h]) r
    | none => false

lemma checkTree_sound {cuts : List Halfspace} {chambers : List Chamber}
    {p : Fin 4 → ℝ} (acc : List Halfspace) (t : DTree)
    (hacc : hsHolds acc p) (ht : checkTree cuts chambers acc t = true) :
    ∃ ch ∈ chambers, hsHolds ch.hs p := by
  induction t generalizing acc with
  | leaf id =>
    simp only [checkTree] at ht
    cases hget : chambers[id]? with
    | none => simp [hget] at ht
    | some ch =>
      simp only [hget, beq_iff_eq] at ht
      exact ⟨ch, List.mem_of_getElem? hget, ht ▸ hacc⟩
  | node ci l r ihl ihr =>
    simp only [checkTree] at ht
    cases hget : cuts[ci]? with
    | none => simp [hget] at ht
    | some h =>
      simp only [hget, Bool.and_eq_true] at ht
      rcases le_or_gt (dot4 h.1 p) (h.2 : ℝ) with hle | hgt
      · refine ihl (acc ++ [h]) ?_ ht.1
        intro x hx
        rcases List.mem_append.mp hx with hxa | hxh
        · exact hacc x hxa
        · simp only [List.mem_singleton] at hxh
          exact hxh ▸ hle
      · refine ihr (acc ++ [negHS h]) ?_ ht.2
        intro x hx
        rcases List.mem_append.mp hx with hxa | hxh
        · exact hacc x hxa
        · simp only [List.mem_singleton] at hxh
          subst hxh
          unfold negHS
          rw [dot4_neg]
          push_cast
          linarith only [hgt]

/-! ## Part 7: S ≤ 1 Markov Proof, Symmetries, LP Reduction, and Main Theorem -/

lemma round4_S_le_one {p : Fin 4 → ℝ} (hp : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hS : p 0 + p 1 + p 2 + p 3 ≤ 1) :
    ∃ μ : (Fin 4 → Bool) → ℝ, GoodDist p μ := by
  let S : ℝ := p 0 + p 1 + p 2 + p 3
  let bZero : Fin 4 → Bool := fun _ => false
  let bUnit : Fin 4 → (Fin 4 → Bool) := fun i d => decide (d = i)
  let μ : (Fin 4 → Bool) → ℝ := fun b =>
    if b = bZero then 1 - S
    else ∑ i : Fin 4, if b = bUnit i then p i else 0
  have hunit_ne_zero : ∀ i : Fin 4, bUnit i ≠ bZero := by
    intro i h
    have := congrFun h i
    simp [bUnit, bZero] at this
  have hunit_inj : Function.Injective bUnit := by
    intro i j h
    have := congrFun h i
    simp [bUnit] at this
    exact this
  have hμ_zero : μ bZero = 1 - S := by simp [μ]
  have hμ_unit : ∀ i : Fin 4, μ (bUnit i) = p i := by
    intro i
    simp only [μ, hunit_ne_zero i, ↓reduceIte]
    have hrew : ∀ j : Fin 4, (if bUnit i = bUnit j then p j else 0) = if j = i then p j else 0 := by
      intro j
      by_cases hij : j = i
      · subst hij; simp
      · have : bUnit i ≠ bUnit j := fun h => hij (hunit_inj h).symm
        simp [hij, this]
    simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hμ_nonneg : ∀ b, 0 ≤ μ b := by
    intro b
    unfold μ
    split_ifs
    · linarith only [hS]
    · exact Finset.sum_nonneg fun i _ => by split_ifs; exact (hp i).1; exact le_refl 0
  have hμ_sum_filter : ∀ (P : (Fin 4 → Bool) → Prop) [DecidablePred P],
      ∑ b ∈ Finset.univ.filter P, μ b =
        (if P bZero then 1 - S else 0) + ∑ i : Fin 4, if P (bUnit i) then p i else 0 := by
    intro P _
    have hsplit : ∑ b ∈ Finset.univ.filter P, μ b =
        (∑ b ∈ Finset.univ.filter P, if b = bZero then 1 - S else 0) +
        ∑ b ∈ Finset.univ.filter P, if b = bZero then 0 else ∑ i : Fin 4, if b = bUnit i then p i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold μ; split_ifs <;> ring
    rw [hsplit]
    congr 1
    · rw [Finset.sum_filter]
      have hrew : ∀ b, (if P b then (if b = bZero then 1 - S else 0) else 0) =
          if b = bZero then (if P bZero then 1 - S else 0) else 0 := by
        intro b; by_cases h : b = bZero <;> simp [h]
      simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [Finset.sum_filter]
      have hrew : ∀ b, (if P b then (if b = bZero then 0 else ∑ i : Fin 4, if b = bUnit i then p i else 0) else 0) =
          ∑ i : Fin 4, if b = bUnit i then (if P (bUnit i) then p i else 0) else 0 := by
        intro b
        by_cases hz : b = bZero
        · subst hz
          simp only [↓reduceIte, ite_self]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [(hunit_ne_zero i).symm]
        · simp only [hz, ↓reduceIte]
          by_cases hPb : P b
          · simp only [hPb, ↓reduceIte]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hbi : b = bUnit i
            · subst hbi; simp [hPb]
            · simp [hbi]
          · simp only [hPb, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hbi : b = bUnit i
            · subst hbi; simp [hPb]
            · simp [hbi]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Finset.sum_ite_eq']
  have hμ_sum : ∑ b : Fin 4 → Bool, μ b = 1 := by
    have := hμ_sum_filter (fun _ => True)
    simp only [Finset.filter_true, ↓reduceIte, Fin.sum_univ_four] at this
    rw [this]; dsimp only [S]; ring
  refine ⟨μ, hμ_nonneg, by rw [hμ_sum]; norm_num, ?_⟩
  intro v hv
  rw [hμ_sum]
  let M : ℝ := ∑ i : Fin 4, p i * v i
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (hv i).1
  have hM1 : M ≤ S := by
    calc M ≤ ∑ i : Fin 4, p i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (hp i).1
      _ = S := by simp [S, Fin.sum_univ_four]
  have herr_zero : err4 bZero p v = -M := by
    simp [err4, bZero, M, Finset.sum_neg_distrib]
  have herr_unit : ∀ i : Fin 4, err4 (bUnit i) p v = v i - M := by
    intro i
    unfold err4
    have h1 : ∑ d : Fin 4, ((if bUnit i d then (1 : ℝ) else 0) - p d) * v d =
        (∑ d : Fin 4, (if bUnit i d then (1 : ℝ) else 0) * v d) - M := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1]
    have h2 : ∑ d : Fin 4, (if bUnit i d then (1 : ℝ) else 0) * v d = v i := by
      simp [bUnit, Finset.sum_ite_eq']
    rw [h2]
  have hpass_add_fail :
      (∑ b ∈ Finset.univ.filter (fun b => |err4 b p v| ≤ (1 : ℝ) / 2), μ b) +
      (∑ b ∈ Finset.univ.filter (fun b => ¬ (|err4 b p v| ≤ (1 : ℝ) / 2)), μ b) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hμ_sum]
  suffices hfail : ∑ b ∈ Finset.univ.filter (fun b => ¬ (|err4 b p v| ≤ (1 : ℝ) / 2)), μ b < 1 / 2 by
    linarith only [hpass_add_fail, hfail]
  rw [hμ_sum_filter]
  rcases le_or_gt M (1 / 2) with hMle | hMgt
  · have hz_ok : |err4 bZero p v| ≤ (1 : ℝ) / 2 := by
      rw [herr_zero, abs_neg, abs_of_nonneg hM0]; exact hMle
    simp only [hz_ok, not_true_eq_false, ↓reduceIte, zero_add]
    let Fset := Finset.univ.filter (fun i : Fin 4 => ¬ (|err4 (bUnit i) p v| ≤ (1 : ℝ) / 2))
    have hF_eq : ∑ i : Fin 4, (if ¬ (|err4 (bUnit i) p v| ≤ (1 : ℝ) / 2) then p i else 0) =
        ∑ i ∈ Fset, p i := by
      rw [Finset.sum_filter]
    rw [hF_eq]
    by_cases hF0 : ∑ i ∈ Fset, p i = 0
    · rw [hF0]; norm_num
    · have hFpos : 0 < ∑ i ∈ Fset, p i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => (hp i).1) (Ne.symm hF0)
      have hex : ∃ i ∈ Fset, 0 < p i := by
        by_contra hall; push Not at hall
        have := Finset.sum_nonpos hall; linarith only [hFpos, this]
      have hgt_i : ∀ i ∈ Fset, M + 1 / 2 < v i := by
        intro i hi
        have hnot : ¬ (|v i - M| ≤ 1 / 2) := by
          rw [← herr_unit i]; exact (Finset.mem_filter.mp hi).2
        rw [abs_le] at hnot
        have hlo : -(1 / 2) ≤ v i - M := by linarith only [(hv i).1, hMle]
        push Not at hnot
        exact by linarith only [hnot hlo]
      have hmarkov : (∑ i ∈ Fset, p i) * (M + 1 / 2) < ∑ i ∈ Fset, p i * v i := by
        rw [Finset.sum_mul]
        rcases hex with ⟨i0, hi0, hpi0⟩
        refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (le_of_lt (hgt_i i hi)) (hp i).1)
          ⟨i0, hi0, mul_lt_mul_of_pos_left (hgt_i i0 hi0) hpi0⟩
      have hleM : ∑ i ∈ Fset, p i * v i ≤ M :=
        Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hp i).1 (hv i).1
      nlinarith only [hmarkov, hleM, hM0, hMle]
  · have hz_fail : ¬ (|err4 bZero p v| ≤ (1 : ℝ) / 2) := by
      rw [herr_zero, abs_neg, abs_of_nonneg hM0]; linarith only [hMgt]
    rw [if_pos hz_fail]
    let Fset := Finset.univ.filter (fun i : Fin 4 => ¬ (|err4 (bUnit i) p v| ≤ (1 : ℝ) / 2))
    have hF_eq : ∑ i : Fin 4, (if ¬ (|err4 (bUnit i) p v| ≤ (1 : ℝ) / 2) then p i else 0) =
        ∑ i ∈ Fset, p i := by rw [Finset.sum_filter]
    rw [hF_eq]
    have hgt_i : ∀ i ∈ Fset, 3 / 2 - M < 1 - v i := by
      intro i hi
      have hnot : ¬ (|v i - M| ≤ 1 / 2) := by
        rw [← herr_unit i]; exact (Finset.mem_filter.mp hi).2
      rw [abs_le] at hnot
      have hhi : v i - M ≤ 1 / 2 := by linarith only [(hv i).2, hMgt]
      by_contra hle
      exact hnot ⟨by linarith only [hle], hhi⟩
    have hsum1m : (1 - S) + ∑ i : Fin 4, p i * (1 - v i) = 1 - M := by
      have hrew : ∀ i : Fin 4, p i * (1 - v i) = p i - p i * v i := fun i => by ring
      simp_rw [hrew, Finset.sum_sub_distrib]
      have hSp : ∑ i : Fin 4, p i = S := by simp [S, Fin.sum_univ_four]
      rw [hSp]; ring
    have hF_le : (∑ i ∈ Fset, p i) * (3 / 2 - M) ≤ ∑ i ∈ Fset, p i * (1 - v i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_of_lt (hgt_i i hi)) (hp i).1
    have hF_sub : ∑ i ∈ Fset, p i * (1 - v i) ≤ ∑ i : Fin 4, p i * (1 - v i) :=
      Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hp i).1 (by linarith only [(hv i).2])
    have h0_le : (1 - S) * (3 / 2 - M) ≤ (1 - S) * 1 := by
      nlinarith only [hS, hMgt]
    by_cases hS1 : S < 1
    · have h0_lt : (1 - S) * (3 / 2 - M) < (1 - S) * 1 := by nlinarith only [hS1, hMgt]
      have hstrict : (1 - S + ∑ i ∈ Fset, p i) * (3 / 2 - M) < 1 - M := by
        linarith only [h0_lt, hF_le, hF_sub, hsum1m]
      nlinarith only [hstrict, hMgt, hM1, hS]
    · have hSeq : S = 1 := by linarith only [hS, hS1]
      by_cases hF0 : ∑ i ∈ Fset, p i = 0
      · rw [hSeq, hF0]; norm_num
      · have hFpos : 0 < ∑ i ∈ Fset, p i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => (hp i).1) (Ne.symm hF0)
        have hex : ∃ i ∈ Fset, 0 < p i := by
          by_contra hall; push Not at hall
          have := Finset.sum_nonpos hall; linarith only [hFpos, this]
        rcases hex with ⟨i0, hi0, hpi0⟩
        have hF_lt : (∑ i ∈ Fset, p i) * (3 / 2 - M) < ∑ i ∈ Fset, p i * (1 - v i) := by
          rw [Finset.sum_mul]
          exact Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (le_of_lt (hgt_i i hi)) (hp i).1)
            ⟨i0, hi0, mul_lt_mul_of_pos_left (hgt_i i0 hi0) hpi0⟩
        have hstrict : (1 - S + ∑ i ∈ Fset, p i) * (3 / 2 - M) < 1 - M := by
          linarith only [h0_le, hF_lt, hF_sub, hsum1m]
        nlinarith only [hstrict, hMgt, hM1, hS]

lemma goodDist_flip {p : Fin 4 → ℝ} {μ : (Fin 4 → Bool) → ℝ}
    (h : GoodDist (fun i => 1 - p i) μ) :
    GoodDist p (fun b => μ (fun i => !(b i))) := by
  let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun b i => !(b i)
      invFun := fun b i => !(b i)
      left_inv := fun b => by ext i; simp
      right_inv := fun b => by ext i; simp }
  rcases h with ⟨hnn, hpos, hprob⟩
  refine ⟨fun b => hnn (flip b), ?_, ?_⟩
  · dsimp only
    have heq : ∑ b, μ (flip b) = ∑ b, μ b := Equiv.sum_comp flip μ
    exact heq.symm ▸ hpos
  · intro v hv
    dsimp only
    have heq : ∑ b, μ (flip b) = ∑ b, μ b := Equiv.sum_comp flip μ
    have herr : ∀ b, err4 b p v = -err4 (flip b) (fun i => 1 - p i) v := by
      intro b
      unfold err4
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hflip : flip b i = !(b i) := rfl
      rw [hflip]
      cases b i
      · change ((0 : ℝ) - p i) * v i = -(((1 : ℝ) - (1 - p i)) * v i); ring
      · change ((1 : ℝ) - p i) * v i = -(((0 : ℝ) - (1 - p i)) * v i); ring
    have hfilt : ∑ b ∈ Finset.univ.filter (fun b => |err4 b p v| ≤ (1 : ℝ) / 2), μ (flip b) =
        ∑ b ∈ Finset.univ.filter (fun b => |err4 b (fun i => 1 - p i) v| ≤ (1 : ℝ) / 2), μ b := by
      simp_rw [Finset.sum_filter, herr, abs_neg]
      exact Equiv.sum_comp flip (fun b => if |err4 b (fun i => 1 - p i) v| ≤ (1 : ℝ) / 2 then μ b else 0)
    change ∑ b, μ (flip b) < 2 * ∑ b ∈ Finset.univ.filter (fun b => |err4 b p v| ≤ (1 : ℝ) / 2), μ (flip b)
    rw [heq, hfilt]
    exact hprob v hv

lemma goodDist_perm {p : Fin 4 → ℝ} (σ : Equiv.Perm (Fin 4)) {μ : (Fin 4 → Bool) → ℝ}
    (h : GoodDist (p ∘ σ) μ) :
    GoodDist p (fun b => μ (b ∘ σ)) := by
  let permB : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun b => b ∘ σ
      invFun := fun b => b ∘ σ.symm
      left_inv := fun b => by ext i; simp
      right_inv := fun b => by ext i; simp }
  rcases h with ⟨hnn, hpos, hprob⟩
  refine ⟨fun b => hnn (permB b), ?_, ?_⟩
  · dsimp only
    have heq : ∑ b, μ (permB b) = ∑ b, μ b := Equiv.sum_comp permB μ
    exact heq.symm ▸ hpos
  · intro v hv
    dsimp only
    have heq : ∑ b, μ (permB b) = ∑ b, μ b := Equiv.sum_comp permB μ
    have herr : ∀ b, err4 b p v = err4 (permB b) (p ∘ σ) (v ∘ σ) := by
      intro b
      unfold err4
      exact (Equiv.sum_comp σ (fun i => ((if b i then (1 : ℝ) else 0) - p i) * v i)).symm
    have hfilt : ∑ b ∈ Finset.univ.filter (fun b => |err4 b p v| ≤ (1 : ℝ) / 2), μ (permB b) =
        ∑ b ∈ Finset.univ.filter (fun b => |err4 b (p ∘ σ) (v ∘ σ)| ≤ (1 : ℝ) / 2), μ b := by
      simp_rw [Finset.sum_filter, herr]
      exact Equiv.sum_comp permB (fun b => if |err4 b (p ∘ σ) (v ∘ σ)| ≤ (1 : ℝ) / 2 then μ b else 0)
    change ∑ b, μ (permB b) < 2 * ∑ b ∈ Finset.univ.filter (fun b => |err4 b p v| ≤ (1 : ℝ) / 2), μ (permB b)
    rw [heq, hfilt]
    exact hprob (v ∘ σ) (fun d => hv (σ d))

/-! ## Part 8: LP Vertex Reduction (Fixed) -/

def Feas {n : ℕ} (v : Fin n → Fin 4 → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧ (∀ j : Fin 4, ∑ i, x i * v i j = 0)

noncomputable def freeSet {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => |x i| < 1)

lemma exists_vertex_feas {n : ℕ} (v : Fin n → Fin 4 → ℝ) :
    ∃ x : Fin n → ℝ, Feas v x ∧ (freeSet x).card ≤ 4 := by
  suffices ∀ k : ℕ, ∀ x : Fin n → ℝ, Feas v x → (freeSet x).card ≤ k →
      ∃ y : Fin n → ℝ, Feas v y ∧ (freeSet y).card ≤ 4 by
    refine this n (fun _ => 0) ?_ ?_
    · exact ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun _ => by simp⟩
    · exact (Finset.card_le_univ _).trans (by simp)
  intro k
  induction k with
  | zero =>
    intro x hx hk
    exact ⟨x, hx, Nat.le_trans hk (Nat.zero_le 4)⟩
  | succ k ih =>
    intro x hx hk
    by_cases h4 : (freeSet x).card ≤ 4
    · exact ⟨x, hx, h4⟩
    · have hgt : 4 < (freeSet x).card := Nat.lt_of_not_ge h4
      let F := freeSet x
      let T : (F → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
        { toFun := fun u j => ∑ i : F, u i * v i.1 j
          map_add' := fun u₁ u₂ => by
            ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
      have hrank : Module.finrank ℝ (Fin 4 → ℝ) < Module.finrank ℝ (F → ℝ) := by
        rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        exact hgt
      have hker : LinearMap.ker T ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
        have hle : Module.finrank ℝ (F → ℝ) ≤ Module.finrank ℝ (Fin 4 → ℝ) :=
          LinearMap.finrank_le_finrank_of_injective hinj
        omega
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hTu : ∀ j : Fin 4, ∑ i : F, u i * v i.1 j = 0 := fun j => congrFun hu_ker j
      let S : Finset F := Finset.univ.filter (fun i => u i ≠ 0)
      have hSne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hu_ne
        ext i
        by_contra hne
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      let step : F → ℝ := fun i => if 0 < u i then (1 - x i.1) / u i else (-1 - x i.1) / u i
      have hstep_pos : ∀ i ∈ S, 0 < step i := by
        intro i hi
        have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
        have habs : |x i.1| < 1 := (Finset.mem_filter.mp i.2).2
        rw [abs_lt] at habs
        dsimp only [step]
        split_ifs with hpos
        · exact div_pos (by linarith only [habs.2]) hpos
        · have hneg : u i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
          exact div_pos_of_neg_of_neg (by linarith only [habs.1]) hneg
      obtain ⟨i0, hi0S, hi0min⟩ := Finset.exists_min_image S step hSne
      let t : ℝ := step i0
      have ht_pos : 0 < t := hstep_pos i0 hi0S
      let x' : Fin n → ℝ := fun i => if h : i ∈ F then x i + t * u ⟨i, h⟩ else x i
      have hx'_feas : Feas v x' := by
        constructor
        · intro i
          dsimp only [x']
          split_ifs with hiF
          · have hxi := hx.1 i
            by_cases hu0 : u ⟨i, hiF⟩ = 0
            · simp [hu0, hxi]
            · have hiS : (⟨i, hiF⟩ : F) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
              have ht_le : t ≤ step ⟨i, hiF⟩ := hi0min ⟨i, hiF⟩ hiS
              dsimp only [step] at ht_le
              split_ifs at ht_le with hup
              · have hmul : t * u ⟨i, hiF⟩ ≤ 1 - x i := (le_div_iff₀ hup).mp ht_le
                constructor <;> nlinarith only [hxi.1, ht_pos, hup, hmul]
              · have hun : u ⟨i, hiF⟩ < 0 := lt_of_le_of_ne (le_of_not_gt hup) hu0
                have hmul : -1 - x i ≤ t * u ⟨i, hiF⟩ := (le_div_iff_of_neg hun).mp ht_le
                constructor <;> nlinarith only [hxi.2, ht_pos, hun, hmul]
          · exact hx.1 i
        · intro j
          have hsum_split : ∑ i : Fin n, x' i * v i j =
              (∑ i : Fin n, x i * v i j) + t * ∑ i : F, u i * v i.1 j := by
            have hterm : ∀ i : Fin n, x' i * v i j =
                x i * v i j + if h : i ∈ F then t * (u ⟨i, h⟩ * v i j) else 0 := by
              intro i; dsimp only [x']; split_ifs <;> ring
            simp_rw [hterm, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum]
            have h1 : ∑ i : Fin n, (if h : i ∈ F then t * (u ⟨i, h⟩ * v i j) else 0) =
                ∑ i ∈ F, (if h : i ∈ F then t * (u ⟨i, h⟩ * v i j) else 0) :=
              (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => dif_neg hi).symm
            rw [h1, ← Finset.sum_coe_sort F]
            refine Finset.sum_congr rfl fun i _ => dif_pos i.2
          rw [hsum_split, hx.2 j, hTu j]
          ring
      have hsub : freeSet x' ⊂ freeSet x := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro i hi
          by_contra hiF
          have hxi' : x' i = x i := dif_neg hiF
          have hlt : |x' i| < 1 := (Finset.mem_filter.mp hi).2
          rw [hxi'] at hlt
          exact hiF (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        · intro heq
          have hi0_mem : i0.1 ∈ freeSet x' := heq.symm ▸ i0.2
          have hlt : |x' i0.1| < 1 := (Finset.mem_filter.mp hi0_mem).2
          have hne : u i0 ≠ 0 := (Finset.mem_filter.mp hi0S).2
          have hx0 : x' i0.1 = x i0.1 + t * u i0 := dif_pos i0.2
          rw [hx0] at hlt
          dsimp only [t, step] at hlt
          split_ifs at hlt with hpos
          · rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hlt
            norm_num at hlt
          · rw [div_mul_cancel₀ _ hne] at hlt
            norm_num at hlt
      have hcard_lt : (freeSet x').card < (freeSet x).card := Finset.card_lt_card hsub
      exact ih x' hx'_feas (by omega)

/-! ## Part 9: 30-Chamber Certificate Data -/
def initHS : List Halfspace := [
  ((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4)
]

def cutHS : List Halfspace := [
  ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, 2), 1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((2, 0, 0, 2), 1), ((0, 2, 2, 0), 1), ((2, 2, 2, 0), 1), ((0, 2, 0, 2), 3), ((0, 0, 2, 2), 3), ((2, 2, 0, 2), 3), ((2, 0, 2, 2), 3), ((0, 2, 2, 2), 3), ((2, 2, 2, 2), 3)
]

def theTree : DTree :=
  DTree.node 0 (DTree.node 1 (DTree.node 2 (DTree.node 3 (DTree.node 4 (DTree.node 5 (DTree.leaf 0) (DTree.node 6 (DTree.leaf 1) (DTree.leaf 2))) (DTree.leaf 3)) (DTree.node 13 (DTree.leaf 4) (DTree.leaf 5))) (DTree.node 3 (DTree.node 4 (DTree.node 6 (DTree.node 7 (DTree.leaf 6) (DTree.node 13 (DTree.leaf 7) (DTree.leaf 8))) (DTree.node 12 (DTree.node 13 (DTree.leaf 9) (DTree.leaf 10)) (DTree.leaf 11))) (DTree.node 11 (DTree.node 12 (DTree.node 13 (DTree.leaf 12) (DTree.leaf 13)) (DTree.leaf 14)) (DTree.leaf 15))) (DTree.node 10 (DTree.node 11 (DTree.node 12 (DTree.node 13 (DTree.leaf 16) (DTree.leaf 17)) (DTree.leaf 18)) (DTree.leaf 19)) (DTree.leaf 20)))) (DTree.node 3 (DTree.node 9 (DTree.node 11 (DTree.node 12 (DTree.node 13 (DTree.leaf 21) (DTree.leaf 22)) (DTree.leaf 23)) (DTree.leaf 24)) (DTree.leaf 25)) (DTree.node 11 (DTree.node 12 (DTree.leaf 26) (DTree.leaf 27)) (DTree.leaf 28)))) (DTree.leaf 29)

def ch0 : Chamber where
  id := 0
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, 2), 1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((2, 0, 0, 2), 1)]
  atoms := [(8, 1), (4, 1), (2, 1)]
  W := 3
  clauses := [
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (2, [(2, 1), (5, 1), (12, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(5, (1, [(11, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(8, (2, [(1, 1), (2, 2), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(2, 1), (5, 1), (12, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(8, (2, [(1, 1), (3, 1), (5, 1)]))]⟩,
    ⟨[(1, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(9, (1, [(12, 1)]))]⟩,
    ⟨[(1, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(4, (1, [(5, 1), (12, 1)]))]⟩,
  ]

def ch1 : Chamber where
  id := 1
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, 2), 1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((-2, 0, 0, -2), -1), ((0, 2, 2, 0), 1)]
  atoms := [(8, 2), (4, 1), (2, 1), (1, 1)]
  W := 5
  clauses := [
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (3, [(1, 1), (2, 2), (5, 1), (9, 1)])) (some (2, [(2, 1), (9, 2), (13, 1)])) [(5, (1, [(11, 1)]))]⟩,
    ⟨[(0, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 1 (-1) (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (3, [(1, 1), (2, 2), (5, 1), (9, 1)])) (some (2, [(1, 1), (9, 2), (10, 1)])) [(6, (1, [(13, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(8, (2, [(1, 1), (2, 2), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (3, [(1, 1), (2, 2), (5, 1), (9, 1)])) (some (2, [(2, 1), (9, 2), (13, 1)])) [(8, (2, [(1, 1), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (3, [(1, 1), (2, 2), (5, 1), (9, 1)])) (some (2, [(1, 1), (9, 2), (10, 1)])) [(8, (1, [(12, 1)]))]⟩,
    ⟨[(1, true), (2, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1, Term.elim 1 2 1 1] 1 (-1) 1 (-1) (some (2, [(1, 1), (10, 3)])) (some (1, [])) (some (1, [(0, 1), (1, 1), (13, 2)])) (some (2, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(5, (1, [(5, 2), (9, 2)]))]⟩,
    ⟨[(1, false), (2, false), (3, false)], ClauseCert.star3 true 3 (1, [(9, 1)]) (2, [(1, 2), (2, 1), (9, 2), (13, 3)])⟩,
  ]

def ch2 : Chamber where
  id := 2
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, 2), 1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((-2, 0, 0, -2), -1), ((0, -2, -2, 0), -1)]
  atoms := [(8, 3), (4, 2), (2, 2), (12, 1), (1, 1)]
  W := 9
  clauses := [
    ⟨[(3, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(9, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (2, [(2, 1), (13, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(5, (1, [(11, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(8, (2, [(1, 1), (2, 2), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(2, 1), (13, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(8, (2, [(1, 1), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (2, [(2, 1), (13, 1)])) (some (2, [(1, 1), (9, 2), (10, 1)])) [(8, (1, [(12, 1)]))]⟩,
    ⟨[(1, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(4, (1, [(13, 1)]))]⟩,
    ⟨[(1, false), (2, false), (4, false)], ClauseCert.star3 true 3 (1, [(9, 1)]) (1, [(0, 1), (2, 1), (9, 1), (11, 2)])⟩,
  ]

def ch3 : Chamber where
  id := 3
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, 2), 1), ((2, 2, 0, 0), 1), ((-2, 0, -2, 0), -1)]
  atoms := [(8, 3), (4, 3), (12, 1), (2, 1), (1, 1), (3, 1)]
  W := 10
  clauses := [
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(9, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(1, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(8, (2, [(1, 1), (2, 2), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(8, (2, [(1, 1), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (2, [(1, 1), (9, 2), (10, 1)])) [(8, (1, [(3, 1), (11, 1)]))]⟩,
    ⟨[(0, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (1, [(1, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (2, [(1, 1), (9, 2), (10, 1)])) [(8, (1, [(3, 1), (11, 1)]))]⟩,
    ⟨[(1, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(1, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(1, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(4, (1, [(1, 1), (11, 1)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (8, 2), (10, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(4, (1, [(11, 1)]))]⟩,
    ⟨[(1, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (1, [(1, 1)])) (some (2, [(1, 1), (8, 2), (10, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(4, (1, [(11, 1)]))]⟩,
    ⟨[(0, false), (3, false), (4, false)], ClauseCert.star3 true 2 (1, [(8, 1)]) (1, [(3, 1), (9, 2), (10, 1)])⟩,
    ⟨[(1, false), (3, false), (4, false)], ClauseCert.star3 true 3 (1, [(9, 1)]) (1, [(3, 1), (9, 2), (10, 1)])⟩,
  ]

def ch4 : Chamber where
  id := 4
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, 2), 1), ((-2, -2, 0, 0), -1), ((2, 2, 2, 2), 3)]
  atoms := [(8, 2), (4, 2), (2, 2), (12, 1), (10, 1), (6, 1), (1, 1), (9, 1), (5, 1), (3, 1)]
  W := 13
  clauses := [
    ⟨[(0, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(5, (1, [(1, 1), (8, 1)]))]⟩,
    ⟨[(0, false), (8, false)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) 1 (-1) (-1) (some (1, [(1, 1), (2, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(0, false), (9, false)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(1, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(8, (2, [(1, 1), (2, 2), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(8, (2, [(1, 1), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(8, (2, [(1, 1), (3, 1), (5, 1)]))]⟩,
    ⟨[(0, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (3, [(1, 2), (2, 1), (9, 2), (11, 1)])) [(8, (1, [(2, 1), (3, 1), (10, 1)]))]⟩,
    ⟨[(0, true), (8, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (1, [(1, 1), (2, 1)])) (some (3, [(1, 2), (2, 1), (9, 2), (11, 1)])) [(8, (1, [(2, 1), (3, 1), (10, 1)]))]⟩,
    ⟨[(1, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1)])) [(9, (1, [(1, 1), (9, 1)]))]⟩,
    ⟨[(1, false), (7, false)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) (-1) (some (2, [(1, 1), (3, 1), (11, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(1, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(4, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1)])) [(4, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(1, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (11, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(4, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(1, true), (7, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (11, 1)])) (some (1, [(1, 1), (2, 1), (3, 1)])) [(4, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 0 1 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (11, 1)]))]⟩,
    ⟨[(2, false), (7, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 (-1) (some (2, [(1, 1), (2, 2), (3, 1), (11, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(2, false), (8, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) (-1) 1 (some (2, [(1, 1), (2, 2), (3, 1), (11, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(2, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (some (1, [(3, 1)])) [(2, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(2, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (11, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(2, true), (7, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (11, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(1, 1), (2, 1), (3, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(3, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(9, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (11, 1)]))]⟩,
    ⟨[(3, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(8, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (11, 1)]))]⟩,
    ⟨[(3, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (11, 1)])) (some (3, [(1, 2), (2, 1), (9, 2), (11, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(3, true), (6, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (3, 1), (11, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1)])) [(1, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(4, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (11, 1)]))]⟩,
    ⟨[(4, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (11, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (3, [(1, 2), (2, 1), (9, 2), (11, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(5, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (11, 1)])) (some (2, [(1, 1), (3, 1), (11, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (5, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(0, false), (1, false), (2, false), (6, false)], ClauseCert.star3 true 0 (4, [(1, 3), (2, 2), (3, 1), (11, 1)]) (1, [(11, 1)])⟩,
  ]

def ch5 : Chamber where
  id := 5
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, 2), 1), ((-2, -2, 0, 0), -1), ((-2, -2, -2, -2), -3)]
  atoms := [(8, 1), (4, 1), (12, 1), (2, 1), (10, 1), (6, 1), (1, 1), (9, 1), (5, 1), (3, 1)]
  W := 10
  clauses := [
    ⟨[(0, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(5, (1, [(1, 1), (8, 1)]))]⟩,
    ⟨[(0, false), (8, false)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) 1 (-1) (-1) (some (1, [(1, 1), (2, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(0, false), (9, false)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(1, 1)])) (some (1, [])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(8, (2, [(1, 1), (2, 2), (3, 1), (11, 1)]))]⟩,
    ⟨[(0, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(8, (2, [(1, 1), (3, 1), (11, 1)]))]⟩,
    ⟨[(0, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(8, (2, [(1, 1), (3, 1), (11, 1)]))]⟩,
    ⟨[(0, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(1, 1), (2, 1), (3, 1), (9, 2)])) [(8, (1, [(2, 1), (3, 1), (10, 1)]))]⟩,
    ⟨[(0, true), (8, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (1, [(1, 1), (2, 1)])) (some (1, [(1, 1), (2, 1), (3, 1), (9, 2)])) [(8, (1, [(2, 1), (3, 1), (10, 1)]))]⟩,
    ⟨[(0, true), (9, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (1, [(1, 1)])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(1, 1), (2, 1), (3, 1), (9, 2)])) [(8, (1, [(2, 1), (3, 1), (10, 1)]))]⟩,
    ⟨[(1, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1)])) [(9, (1, [(1, 1), (9, 1)]))]⟩,
    ⟨[(1, false), (7, false)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) (-1) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(1, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (11, 1)])) [(4, (3, [(1, 2), (2, 1), (9, 2), (11, 2)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1)])) [(4, (3, [(1, 2), (2, 1), (9, 2), (11, 2)]))]⟩,
    ⟨[(1, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (11, 1)])) [(4, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(1, true), (7, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(1, 1), (2, 1), (3, 1)])) [(4, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(1, true), (9, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (1, [(1, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (11, 1)])) [(4, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(2, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(9, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(2, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(8, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(2, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(1, 1), (2, 1), (3, 1), (9, 2)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(2, false), (7, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(9, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(2, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(12, (1, [(1, 1), (11, 1)]))]⟩,
    ⟨[(2, true), (6, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1)])) [(1, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(3, false), (7, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 (-1) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(2, 1), (3, 1), (9, 2)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(3, false), (8, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) (-1) 1 (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (4, [(1, 1), (2, 2), (3, 3), (11, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(3, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (11, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(3, true), (7, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(1, 1), (2, 1), (3, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(3, true), (8, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [(1, 1), (2, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (11, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(4, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(4, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(1, 1), (2, 1), (3, 1), (9, 2)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(4, false), (7, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(9, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(4, true), (6, true)], ClauseCert.farkas [Term.elim 0 1 1 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (3, [(1, 1), (2, 2), (9, 1), (11, 1)])) (some (1, [(2, 1), (3, 1)])) [(1, (1, [(10, 1)]))]⟩,
    ⟨[(4, true), (8, true)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) 1 (some (1, [(1, 1), (2, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(11, (1, [(11, 1)]))]⟩,
    ⟨[(5, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) (-1) 1 (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (11, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(5, true), (6, true)], ClauseCert.farkas [Term.elim 0 1 1 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (4, [(1, 1), (2, 2), (3, 3), (11, 1)])) [(1, (1, [(10, 1)]))]⟩,
    ⟨[(5, true), (7, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 1 (-1) 1 (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (1, [(3, 1), (9, 2)])) [(11, (1, [(11, 1)]))]⟩,
  ]

def ch6 : Chamber where
  id := 6
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((0, 2, 2, 0), 1), ((2, 2, 2, 0), 1)]
  atoms := [(8, 1)]
  W := 1
  clauses := [
    ⟨[(0, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 1 (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(0, 1), (1, 1), (2, 1)])) (some (1, [(4, 1)])) [(7, (1, [(13, 1)]))]⟩,
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(0, 1), (1, 1), (2, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
  ]

def ch7 : Chamber where
  id := 7
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((0, 2, 2, 0), 1), ((-2, -2, -2, 0), -1), ((2, 2, 2, 2), 3)]
  atoms := [(8, 3), (4, 1), (12, 1), (2, 1), (10, 1), (1, 1), (9, 1)]
  W := 9
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (3, [(1, 1), (2, 2), (13, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(4, false)], ClauseCert.farkas [Term.lit 0 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (2, [(2, 1), (12, 1)])) (some (3, [(1, 1), (2, 2), (13, 1)])) (some (1, [(4, 1)])) [(5, (1, [(11, 1)]))]⟩,
    ⟨[(6, false)], ClauseCert.farkas [Term.lit 0 1] (-1) 1 1 (-1) (some (2, [(1, 1), (10, 1)])) (some (1, [(0, 1), (1, 1)])) (some (3, [(1, 1), (2, 2), (13, 1)])) (some (1, [(4, 1)])) [(6, (1, [(12, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) 0 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (none) [(3, (1, [(10, 1)])), (11, (1, [(14, 1)]))]⟩,
    ⟨[(0, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 0 (some (1, [(0, 1)])) (some (1, [])) (some (3, [(1, 1), (2, 2), (13, 1)])) (none) [(5, (1, [(11, 1)])), (13, (1, [(14, 1)]))]⟩,
    ⟨[(0, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 1 0 (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (3, [(1, 1), (2, 2), (13, 1)])) (none) [(6, (1, [(12, 1)])), (14, (1, [(14, 1)]))]⟩,
    ⟨[(1, true), (2, true), (3, true), (4, true), (5, true)], ClauseCert.farkas [Term.elim 2 0 1 1, Term.elim 0 2 2 1, Term.elim 0 4 2 1, Term.elim 4 2 0 1] 1 1 1 (-1) (some (1, [(1, 1), (2, 1), (11, 2)])) (some (2, [(1, 2), (2, 3), (12, 5)])) (some (1, [(0, 1), (1, 1), (12, 2)])) (some (1, [(9, 4)])) [(7, (1, [(13, 4)]))]⟩,
    ⟨[(1, true), (2, true), (3, true), (4, true), (6, true)], ClauseCert.farkas [Term.elim 2 0 1 1, Term.elim 0 2 2 1, Term.elim 0 4 2 1] 1 1 1 (-1) (some (1, [(1, 1), (2, 1), (11, 2)])) (some (2, [(2, 1), (12, 3)])) (some (1, [(12, 1)])) (some (3, [(1, 1), (2, 2), (5, 1), (9, 8)])) [(7, (1, [(13, 3)]))]⟩,
    ⟨[(1, true), (2, true), (3, true), (5, true), (6, true)], ClauseCert.farkas [Term.elim 2 0 1 1, Term.elim 0 2 2 1, Term.elim 0 3 2 1, Term.elim 3 2 0 1] 1 1 1 (-1) (some (1, [(1, 1), (2, 1), (11, 2)])) (some (2, [(1, 2), (2, 3), (12, 5)])) (some (1, [(0, 1), (1, 1), (12, 2)])) (some (1, [(9, 4)])) [(7, (1, [(13, 4)]))]⟩,
    ⟨[(1, true), (2, true), (4, true), (5, true), (6, true)], ClauseCert.farkas [Term.elim 2 0 1 1, Term.elim 0 2 2 1, Term.elim 0 3 2 1, Term.elim 3 2 0 1] 1 1 1 (-1) (some (1, [(1, 1), (2, 1), (11, 2)])) (some (2, [(1, 2), (2, 3), (12, 5)])) (some (1, [(0, 1), (1, 1), (12, 2)])) (some (1, [(0, 1), (2, 1), (9, 4)])) [(7, (1, [(13, 4)]))]⟩,
    ⟨[(1, true), (3, true), (4, true), (5, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 1 1, Term.elim 0 1 2 1, Term.elim 0 3 2 1, Term.elim 3 1 0 1] 1 1 1 (-1) (some (1, [(1, 1), (2, 1), (11, 2)])) (some (2, [(1, 2), (2, 3), (12, 5)])) (some (1, [(0, 1), (1, 1), (12, 2)])) (some (1, [(9, 4)])) [(7, (1, [(13, 4)]))]⟩,
    ⟨[(2, true), (3, true), (4, true), (5, true), (6, true)], ClauseCert.farkas [Term.lit 3 1, Term.elim 1 0 1 2, Term.elim 3 1 0 1] 1 1 1 (-1) (some (2, [(1, 3), (10, 3)])) (some (2, [(1, 2), (2, 3), (12, 3)])) (some (1, [(0, 2), (1, 2), (12, 4)])) (some (1, [(0, 2), (1, 2), (9, 4)])) [(7, (1, [(13, 4)]))]⟩,
  ]

def ch8 : Chamber where
  id := 8
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((0, 2, 2, 0), 1), ((-2, -2, -2, 0), -1), ((-2, -2, -2, -2), -3)]
  atoms := [(8, 2), (12, 1), (10, 1), (9, 1)]
  W := 5
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (3, [(1, 1), (2, 2), (13, 1)])) (some (1, [(4, 1)])) [(8, (2, [(1, 2), (2, 1), (12, 3), (14, 2)]))]⟩,
    ⟨[(1, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (2, [(2, 1), (12, 1)])) (some (3, [(1, 1), (2, 2), (13, 1)])) (some (1, [(4, 1)])) [(5, (1, [(11, 1)]))]⟩,
    ⟨[(3, false)], ClauseCert.farkas [Term.lit 0 1] (-1) 1 1 (-1) (some (2, [(1, 1), (10, 1)])) (some (1, [(0, 1), (1, 1)])) (some (3, [(1, 1), (2, 2), (13, 1)])) (some (1, [(4, 1)])) [(6, (1, [(12, 1)]))]⟩,
    ⟨[(1, true), (2, true), (3, true)], ClauseCert.star3 false 3 (2, [(1, 2), (2, 1), (12, 3), (14, 2)]) (1, [(14, 1)])⟩,
  ]

def ch9 : Chamber where
  id := 9
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((0, -2, -2, 0), -1), ((0, 2, 2, 2), 3), ((2, 2, 2, 2), 3)]
  atoms := [(8, 2), (4, 1), (12, 1), (2, 1), (10, 1)]
  W := 6
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(2, 1), (12, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(4, false)], ClauseCert.farkas [Term.lit 0 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (2, [(2, 1), (12, 1)])) (some (1, [(4, 1)])) [(5, (1, [(11, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) 0 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (none) [(3, (1, [(10, 1)])), (11, (1, [(14, 1)]))]⟩,
    ⟨[(0, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 0 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(2, 1), (12, 1)])) (none) [(5, (1, [(11, 1)])), (13, (1, [(14, 1)]))]⟩,
    ⟨[(1, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(9, 1)])) [(4, (1, [(12, 1)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1)])) [(4, (1, [(12, 1)]))]⟩,
    ⟨[(2, true), (3, true)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (some (1, [(3, 1)])) [(2, (1, [(12, 1)]))]⟩,
  ]

def ch10 : Chamber where
  id := 10
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((0, -2, -2, 0), -1), ((0, 2, 2, 2), 3), ((-2, -2, -2, -2), -3)]
  atoms := [(8, 3), (12, 2), (10, 2), (2, 1), (9, 1)]
  W := 9
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(2, 1), (12, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(1, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (2, [(2, 1), (12, 1)])) (some (1, [(4, 1)])) [(5, (1, [(11, 1)]))]⟩,
    ⟨[(1, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(11, 1), (14, 1)])) [(4, (1, [(12, 1)]))]⟩,
    ⟨[(3, false), (4, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 1 (some (1, [(10, 1)])) (some (1, [])) (some (2, [(2, 1), (12, 1)])) (some (1, [(11, 1), (14, 1)])) [(12, (1, [(13, 1)]))]⟩,
    ⟨[(1, true), (2, true), (4, true)], ClauseCert.star3 false 3 (1, [(9, 1)]) (1, [(14, 1)])⟩,
  ]

def ch11 : Chamber where
  id := 11
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((2, 0, 2, 0), 1), ((0, -2, -2, 0), -1), ((0, -2, -2, -2), -3)]
  atoms := [(8, 1), (12, 1), (10, 1)]
  W := 3
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(2, 1), (12, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(1, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (2, [(2, 1), (12, 1)])) (some (1, [(4, 1)])) [(5, (1, [(11, 1)]))]⟩,
    ⟨[(1, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(12, (1, [(13, 1)]))]⟩,
  ]

def ch12 : Chamber where
  id := 12
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((-2, 0, -2, 0), -1), ((2, 0, 2, 2), 3), ((0, 2, 2, 2), 3), ((2, 2, 2, 2), 3)]
  atoms := [(8, 3), (4, 2), (12, 2), (2, 1), (1, 1)]
  W := 9
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) 0 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (none) [(3, (1, [(10, 1)])), (11, (1, [(14, 1)]))]⟩,
    ⟨[(1, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(9, 1)])) [(4, (1, [(1, 1), (11, 1)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (8, 2), (10, 1)])) (some (1, [(9, 1)])) [(4, (1, [(11, 1)]))]⟩,
    ⟨[(0, false), (3, false), (4, false)], ClauseCert.star3 true 2 (1, [(8, 1)]) (1, [(14, 1)])⟩,
  ]

def ch13 : Chamber where
  id := 13
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((-2, 0, -2, 0), -1), ((2, 0, 2, 2), 3), ((0, 2, 2, 2), 3), ((-2, -2, -2, -2), -3)]
  atoms := [(8, 3), (12, 3), (10, 2), (4, 1), (9, 1), (3, 1)]
  W := 11
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(1, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 0 (some (1, [(1, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 1), (11, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(13, 1)]))]⟩,
    ⟨[(1, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 0 (some (1, [(1, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (none) [(5, (1, [(11, 1)])), (13, (1, [(14, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (some (1, [(10, 1), (14, 1)])) [(9, (1, [(12, 1)]))]⟩,
    ⟨[(2, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (1, [(10, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(2, true), (3, true)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1)])) [(4, (1, [(1, 1), (11, 1)]))]⟩,
    ⟨[(3, false), (4, false)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) 1 (some (2, [(1, 1), (8, 2), (10, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(10, 1), (14, 1)])) [(10, (1, [(13, 1)]))]⟩,
    ⟨[(3, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (8, 2), (10, 1)])) (some (2, [(1, 1), (9, 2), (10, 1)])) [(4, (1, [(11, 1)]))]⟩,
    ⟨[(1, true), (2, true), (4, true)], ClauseCert.star3 false 3 (1, [(9, 1)]) (1, [(14, 1)])⟩,
  ]

def ch14 : Chamber where
  id := 14
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((-2, 0, -2, 0), -1), ((2, 0, 2, 2), 3), ((0, -2, -2, -2), -3)]
  atoms := [(12, 3), (8, 2), (10, 2), (4, 1), (11, 1)]
  W := 9
  clauses := [
    ⟨[(0, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(1, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(4, false)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (2, [(1, 1), (10, 1)])) (some (1, [(7, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(12, (1, [(13, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (some (3, [(2, 2), (3, 1), (13, 2)])) [(9, (1, [(12, 1)]))]⟩,
    ⟨[(3, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (1, [(1, 1)])) (some (2, [(1, 1), (8, 2), (10, 1)])) (some (1, [(8, 1), (10, 1), (13, 1)])) [(4, (1, [(11, 1)]))]⟩,
  ]

def ch15 : Chamber where
  id := 15
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((2, 2, 0, 0), 1), ((-2, 0, -2, 0), -1), ((-2, 0, -2, -2), -3)]
  atoms := [(12, 3), (8, 2), (10, 1), (9, 1), (11, 1)]
  W := 8
  clauses := [
    ⟨[(0, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(1, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(4, 1)])) [(8, (2, [(1, 1), (8, 2), (10, 1), (12, 2)]))]⟩,
    ⟨[(4, false)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (2, [(1, 1), (10, 1)])) (some (1, [(7, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(12, (1, [(1, 1), (12, 1)]))]⟩,
    ⟨[(0, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 1 (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (2, [(1, 1), (8, 2), (10, 1)])) (some (1, [(4, 1)])) [(12, (1, [(12, 1)]))]⟩,
    ⟨[(0, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 1 (some (1, [])) (some (1, [(1, 1)])) (some (2, [(1, 1), (8, 2), (10, 1)])) (some (1, [(4, 1)])) [(12, (1, [(12, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (1, [(10, 1)])) (some (2, [(1, 1), (2, 1), (11, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
  ]

def ch16 : Chamber where
  id := 16
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((-2, -2, 0, 0), -1), ((2, 2, 0, 2), 3), ((2, 0, 2, 2), 3), ((0, 2, 2, 2), 3), ((2, 2, 2, 2), 3)]
  atoms := [(8, 1), (4, 1), (12, 1), (2, 1), (10, 1), (1, 1), (9, 1)]
  W := 7
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (2, [(1, 1), (2, 2), (10, 3), (14, 2)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(1, false), (4, false)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (some (1, [(10, 1), (14, 1)])) [(1, (3, [(1, 2), (2, 1), (9, 1), (14, 1)]))]⟩,
    ⟨[(1, false), (6, false)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) (-1) (some (2, [(1, 1), (3, 1), (14, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(10, 1), (14, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(1, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(9, 1)])) [(4, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1)])) [(4, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(1, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (14, 1)])) (some (1, [(9, 1)])) [(4, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (10, 1), (14, 1)])) [(1, (3, [(1, 2), (2, 1), (9, 1), (14, 1)]))]⟩,
    ⟨[(2, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (2, [(1, 1), (2, 2), (10, 3), (14, 2)])) [(1, (3, [(1, 2), (2, 1), (9, 1), (14, 1)]))]⟩,
    ⟨[(2, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (14, 1)])) (some (1, [(1, 1), (2, 1), (10, 1), (14, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(2, true), (3, true)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (some (1, [(3, 1)])) [(2, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(2, true), (5, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (3, 1), (14, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1)])) [(1, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(3, false), (6, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 (-1) (some (3, [(1, 1), (2, 2), (9, 2), (14, 2)])) (some (1, [])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(2, 1), (10, 1), (14, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(3, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (3, [(1, 1), (2, 2), (9, 2), (14, 2)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(9, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(4, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (3, [(1, 1), (2, 2), (9, 2), (14, 2)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(1, 1), (2, 1), (10, 1), (14, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, false), (1, false), (3, false), (5, false)], ClauseCert.star3 true 0 (3, [(1, 2), (2, 1), (9, 1), (14, 1)]) (1, [(14, 1)])⟩,
  ]

def ch17 : Chamber where
  id := 17
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((-2, -2, 0, 0), -1), ((2, 2, 0, 2), 3), ((2, 0, 2, 2), 3), ((0, 2, 2, 2), 3), ((-2, -2, -2, -2), -3)]
  atoms := [(8, 2), (12, 2), (10, 2), (4, 1), (2, 1), (6, 1), (1, 1), (9, 1), (5, 1), (3, 1)]
  W := 13
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(0, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 0 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1)])) (none) [(5, (1, [(1, 1), (8, 1)])), (13, (1, [(12, 1)]))]⟩,
    ⟨[(0, false), (8, false)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) 1 (-1) 0 (some (1, [(1, 1), (2, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (none) [(2, (1, [(7, 1)])), (10, (1, [(13, 1)]))]⟩,
    ⟨[(1, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(1, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 0 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (none) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)])), (9, (1, [(11, 1)]))]⟩,
    ⟨[(1, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 0 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(8, 1)])) (none) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)])), (9, (1, [(11, 1)]))]⟩,
    ⟨[(1, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) 0 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (none) [(2, (1, [(7, 1)])), (10, (1, [(11, 1)]))]⟩,
    ⟨[(1, false), (7, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 0 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (none) [(4, (1, [(1, 1), (2, 1), (10, 1)])), (12, (1, [(1, 1), (14, 1)]))]⟩,
    ⟨[(1, true), (6, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1)])) [(1, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 0 (some (1, [(0, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (none) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)])), (9, (1, [(12, 1)]))]⟩,
    ⟨[(2, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 0 (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (1, [])) (none) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)])), (9, (1, [(12, 1)]))]⟩,
    ⟨[(2, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 0 (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(12, 1)]))]⟩,
    ⟨[(2, false), (7, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(2, true), (3, true)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(2, 1), (3, 1)])) [(4, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(2, true), (6, true)], ClauseCert.farkas [Term.elim 0 1 1 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(2, 1), (3, 1)])) [(1, (1, [(10, 1)]))]⟩,
    ⟨[(2, true), (8, true)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) 0 (some (1, [(1, 1), (2, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (none) [(3, (1, [(10, 1)])), (11, (1, [(14, 1)]))]⟩,
    ⟨[(3, false), (7, false)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) 0 (some (2, [(1, 1), (3, 1), (6, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (none) [(2, (1, [(7, 1)])), (10, (1, [(13, 1)]))]⟩,
    ⟨[(3, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(9, 1)])) [(4, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(3, true), (7, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(1, 1), (2, 1), (3, 1)])) [(4, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(4, false), (7, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 0 (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 2), (10, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(13, 1)]))]⟩,
    ⟨[(4, true), (7, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(1, 1), (2, 1), (3, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(5, true), (7, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 1 (-1) 0 (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(2, 1)])) (some (1, [])) (none) [(3, (1, [(10, 1)])), (11, (1, [(14, 1)]))]⟩,
  ]

def ch18 : Chamber where
  id := 18
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((-2, -2, 0, 0), -1), ((2, 2, 0, 2), 3), ((2, 0, 2, 2), 3), ((0, -2, -2, -2), -3)]
  atoms := [(12, 3), (10, 3), (8, 1), (6, 1), (1, 1), (9, 1), (5, 1), (3, 1)]
  W := 12
  clauses := [
    ⟨[(2, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(4, 1)])) [(8, (1, [(9, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(0, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(8, 1)])) (some (1, [(8, 1), (13, 1)])) [(9, (1, [(11, 1)]))]⟩,
    ⟨[(0, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) 0 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (none) [(2, (1, [(7, 1)])), (10, (1, [(11, 1)]))]⟩,
    ⟨[(0, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(0, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) 0 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (1, [(8, 1)])) (none) [(2, (1, [(7, 1)])), (10, (1, [(11, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(12, (1, [(13, 1)]))]⟩,
    ⟨[(0, true), (4, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (2, [(1, 1), (10, 1)])) (some (1, [])) (some (1, [(3, 1)])) [(1, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(0, true), (7, true)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 (-1) (some (1, [(1, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(8, 1), (13, 1)])) [(5, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(1, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (1, [])) (some (3, [(2, 2), (3, 1), (13, 2)])) [(9, (1, [(12, 1)]))]⟩,
    ⟨[(1, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 0 (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(12, 1)]))]⟩,
    ⟨[(1, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(1, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 0 (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [(1, 1), (2, 1)])) (none) [(4, (1, [(0, 1), (8, 1)])), (12, (1, [(4, 1), (8, 1)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.elim 0 1 1 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(2, 1), (3, 1)])) [(1, (1, [(10, 1)]))]⟩,
    ⟨[(1, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) (-1) (some (1, [(1, 1), (2, 1)])) (some (1, [(2, 1), (8, 2)])) (some (1, [])) (some (3, [(2, 2), (3, 1), (13, 2)])) [(3, (1, [(10, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (1, [(8, 1), (13, 1)])) [(13, (1, [(12, 1)]))]⟩,
    ⟨[(3, true), (5, true)], ClauseCert.farkas [Term.elim 0 1 1 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (1, [(8, 1), (13, 1)])) [(1, (1, [(10, 1)]))]⟩,
  ]

def ch19 : Chamber where
  id := 19
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((-2, -2, 0, 0), -1), ((2, 2, 0, 2), 3), ((-2, 0, -2, -2), -3)]
  atoms := [(12, 2), (10, 2), (9, 2), (2, 1), (6, 1), (1, 1), (5, 1), (11, 1)]
  W := 11
  clauses := [
    ⟨[(7, false)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (4, [(1, 3), (2, 2), (3, 1), (6, 1)])) (some (1, [(7, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(0, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(0, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(1, 1), (8, 1), (12, 1)])) [(9, (1, [(11, 1)]))]⟩,
    ⟨[(0, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(8, 1)])) (some (1, [(1, 1), (8, 1), (12, 1)])) [(9, (1, [(11, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(12, (1, [(1, 1), (12, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 1 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(12, (1, [(12, 1)]))]⟩,
    ⟨[(0, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(1, 1), (8, 1), (12, 1)])) [(4, (1, [(1, 1), (2, 1), (10, 1)]))]⟩,
    ⟨[(0, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(8, 1), (12, 1)])) [(4, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(1, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(1, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 1 (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [(1, 1), (2, 1)])) (some (1, [(8, 1), (12, 1)])) [(12, (1, [(4, 1), (8, 1)]))]⟩,
    ⟨[(1, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(8, 1), (12, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(1, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [(1, 1), (2, 1)])) (some (1, [(8, 1), (12, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(2, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 1 (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (1, [(1, 1), (8, 1), (12, 1)])) [(12, (1, [(4, 1), (8, 1)]))]⟩,
    ⟨[(2, true), (3, true)], ClauseCert.farkas [Term.elim 0 1 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(1, 1), (2, 1), (3, 1)])) [(2, (1, [(10, 1)]))]⟩,
    ⟨[(2, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 1)])) (some (1, [(1, 1), (8, 1), (12, 1)])) [(1, (1, [(10, 1)]))]⟩,
  ]

def ch20 : Chamber where
  id := 20
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), 1), ((0, 0, 0, -2), -1), ((-2, -2, 0, 0), -1), ((-2, -2, 0, -2), -3)]
  atoms := [(12, 1), (10, 1), (9, 1)]
  W := 3
  clauses := [
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(0, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (8, 2)])) (some (1, [(4, 1)])) [(12, (1, [(1, 1), (2, 1), (11, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 1 (some (1, [])) (some (2, [(1, 1), (10, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(12, (1, [(2, 1), (11, 1)]))]⟩,
    ⟨[(1, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 (-1) (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(4, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(1, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) 1 (some (1, [])) (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (2, [(1, 1), (2, 2), (10, 1)])) (some (1, [(4, 1)])) [(10, (1, [(11, 1)]))]⟩,
  ]

def ch21 : Chamber where
  id := 21
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, -2, 0), -1), ((2, 2, 0, 0), 1), ((0, 0, 2, 2), 3), ((2, 0, 2, 2), 3), ((0, 2, 2, 2), 3), ((2, 2, 2, 2), 3)]
  atoms := [(8, 1), (4, 1), (12, 1)]
  W := 3
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(8, (1, [(3, 1), (8, 1)]))]⟩,
    ⟨[(1, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (some (1, [(3, 1), (8, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (some (1, [(4, 1)])) [(3, (1, [(9, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(11, (1, [(13, 1)]))]⟩,
  ]

def ch22 : Chamber where
  id := 22
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, -2, 0), -1), ((2, 2, 0, 0), 1), ((0, 0, 2, 2), 3), ((2, 0, 2, 2), 3), ((0, 2, 2, 2), 3), ((-2, -2, -2, -2), -3)]
  atoms := [(8, 2), (4, 2), (12, 2), (10, 1), (6, 1), (9, 1), (5, 1)]
  W := 10
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(8, (1, [(3, 1), (8, 1)]))]⟩,
    ⟨[(1, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (some (1, [(3, 1), (8, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(2, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (some (1, [(4, 1)])) [(3, (1, [(9, 1)]))]⟩,
    ⟨[(0, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(9, (1, [(11, 1)]))]⟩,
    ⟨[(0, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) 1 (-1) 1 (some (2, [(1, 1), (8, 2), (9, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(10, (1, [(12, 1)]))]⟩,
    ⟨[(1, false), (3, false)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (3, [(2, 1), (3, 2), (12, 2)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(9, (1, [(11, 1)]))]⟩,
    ⟨[(1, false), (5, false)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) 1 (some (4, [(1, 1), (3, 2), (9, 1), (11, 2)])) (some (1, [(0, 1), (1, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(10, (1, [(12, 1)]))]⟩,
    ⟨[(2, true), (3, true), (4, true), (5, true)], ClauseCert.star3 false 3 (1, [(3, 1), (8, 1)]) (1, [(13, 1)])⟩,
    ⟨[(2, true), (3, true), (4, true), (6, true)], ClauseCert.star3 false 2 (1, [(8, 1)]) (1, [(13, 1)])⟩,
    ⟨[(2, true), (3, true), (5, true), (6, true)], ClauseCert.star3 false 3 (1, [(3, 1), (8, 1)]) (1, [(13, 1)])⟩,
    ⟨[(2, true), (4, true), (5, true), (6, true)], ClauseCert.star3 false 2 (1, [(8, 1)]) (1, [(13, 1)])⟩,
  ]

def ch23 : Chamber where
  id := 23
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, -2, 0), -1), ((2, 2, 0, 0), 1), ((0, 0, 2, 2), 3), ((2, 0, 2, 2), 3), ((0, -2, -2, -2), -3)]
  atoms := [(12, 2), (8, 1), (4, 1), (10, 1), (6, 1)]
  W := 6
  clauses := [
    ⟨[(0, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (some (1, [(4, 1)])) [(3, (1, [(9, 1)]))]⟩,
    ⟨[(1, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(8, (1, [(3, 1), (8, 1)]))]⟩,
    ⟨[(2, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (some (1, [(3, 1), (8, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 0 1 (some (1, [(0, 1)])) (some (1, [])) (none) (some (1, [(4, 1)])) [(8, (1, [(3, 1), (8, 1)])), (12, (1, [(12, 1)]))]⟩,
    ⟨[(0, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 0 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(3, 1), (10, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(12, 1)]))]⟩,
    ⟨[(1, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(9, (1, [(11, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 3 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(2, 1), (3, 1)])) (some (1, [(3, 1), (8, 2)])) (some (1, [])) [(5, (1, [(11, 1)]))]⟩,
  ]

def ch24 : Chamber where
  id := 24
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, -2, 0), -1), ((2, 2, 0, 0), 1), ((0, 0, 2, 2), 3), ((-2, 0, -2, -2), -3)]
  atoms := [(12, 3), (8, 1), (4, 1), (10, 1), (6, 1), (5, 1), (7, 1)]
  W := 9
  clauses := [
    ⟨[(0, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (some (1, [(4, 1)])) [(3, (1, [(9, 1)]))]⟩,
    ⟨[(1, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(8, (4, [(1, 1), (3, 2), (9, 1), (11, 2)]))]⟩,
    ⟨[(2, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (some (4, [(1, 1), (3, 2), (9, 1), (11, 2)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 0 1 (some (1, [(0, 1)])) (some (1, [])) (none) (some (1, [(4, 1)])) [(8, (4, [(1, 1), (3, 2), (9, 1), (11, 2)])), (12, (1, [(1, 1), (11, 1)]))]⟩,
    ⟨[(0, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 0 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(3, 1), (10, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(1, 1), (11, 1)]))]⟩,
    ⟨[(0, true), (5, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 0 (some (1, [])) (some (1, [(0, 1), (1, 1)])) (some (2, [(3, 1), (10, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(11, 1)]))]⟩,
    ⟨[(1, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) (-1) (-1) 1 (some (2, [(1, 1), (8, 2), (9, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (2, [(1, 1), (9, 1), (11, 2)])) [(8, (1, [(10, 1)]))]⟩,
    ⟨[(3, false), (5, false)], ClauseCert.farkas [Term.lit 0 1, Term.lit 1 1] (-1) (-1) 1 1 (some (1, [(1, 1), (9, 1)])) (some (1, [(7, 2)])) (some (1, [(8, 2)])) (some (2, [(1, 1), (3, 2), (9, 1), (11, 2)])) [(12, (1, [(10, 2)]))]⟩,
  ]

def ch25 : Chamber where
  id := 25
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, -2, 0), -1), ((2, 2, 0, 0), 1), ((0, 0, -2, -2), -3)]
  atoms := [(12, 1)]
  W := 1
  clauses := [
    ⟨[(0, false)], ClauseCert.farkas [Term.lit 0 1] 1 1 (-1) (-1) (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(3, 1), (4, 1)])) (some (1, [(4, 1)])) [(3, (1, [(9, 1)]))]⟩,
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 1 (some (1, [(0, 1)])) (some (1, [(0, 1), (1, 1)])) (some (1, [(3, 1), (4, 1)])) (some (1, [(4, 1)])) [(12, (1, [(10, 1)]))]⟩,
  ]

def ch26 : Chamber where
  id := 26
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, -2, 0), -1), ((-2, -2, 0, 0), -1), ((2, 0, 2, 2), 3), ((0, 2, 2, 2), 3)]
  atoms := [(8, 1), (4, 1), (12, 1), (10, 1), (6, 1), (9, 1), (5, 1)]
  W := 7
  clauses := [
    ⟨[(0, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (2, [(1, 1), (9, 1)])) (some (1, [(8, 1)])) (some (2, [(1, 1), (8, 2), (9, 1), (11, 2)])) [(8, (1, [(3, 1), (8, 1)]))]⟩,
    ⟨[(1, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (2, [(1, 1), (9, 1)])) (some (4, [(1, 1), (3, 2), (9, 1), (11, 2)])) (some (1, [(3, 1), (8, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(9, (1, [(10, 1)]))]⟩,
    ⟨[(0, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) 1 (-1) 1 (some (1, [(1, 1), (2, 1)])) (some (2, [(1, 1), (9, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(10, (1, [(11, 1)]))]⟩,
    ⟨[(1, false), (3, false)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (3, [(2, 1), (3, 2), (11, 2)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(9, (1, [(10, 1)]))]⟩,
    ⟨[(1, false), (5, false)], ClauseCert.farkas [Term.elim 0 1 2 1] (-1) 1 (-1) 1 (some (2, [(1, 1), (3, 1), (6, 1)])) (some (2, [(1, 1), (9, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(10, (1, [(11, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (3, [(2, 1), (3, 2), (11, 2)])) (some (2, [(1, 1), (8, 2), (9, 1), (11, 2)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(2, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) (-1) (some (1, [(0, 1)])) (some (1, [])) (some (4, [(1, 1), (3, 2), (9, 1), (11, 2)])) (some (1, [(8, 1), (11, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)]))]⟩,
    ⟨[(2, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (9, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (2, [(1, 1), (8, 2), (9, 1), (11, 2)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(3, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(9, (1, [(10, 1)]))]⟩,
    ⟨[(3, true), (6, true)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 1 (-1) (-1) (some (1, [(1, 1), (2, 1)])) (some (3, [(2, 1), (3, 2), (11, 2)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(3, (1, [(9, 1)]))]⟩,
    ⟨[(4, true), (5, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 1 (-1) (-1) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(3, (1, [(9, 1)]))]⟩,
  ]

def ch27 : Chamber where
  id := 27
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, -2, 0), -1), ((-2, -2, 0, 0), -1), ((2, 0, 2, 2), 3), ((0, -2, -2, -2), -3)]
  atoms := [(12, 2), (10, 2), (6, 2), (8, 1), (4, 1), (9, 1), (5, 1)]
  W := 10
  clauses := [
    ⟨[(3, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (2, [(1, 1), (9, 1)])) (some (1, [(8, 1)])) (some (1, [(4, 1)])) [(8, (1, [(3, 1), (8, 1)]))]⟩,
    ⟨[(4, true)], ClauseCert.farkas [Term.lit 0 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (2, [(1, 1), (9, 1)])) (some (2, [(3, 1), (6, 1), (9, 1)])) (some (1, [(3, 1), (8, 1)])) [(4, (1, [(8, 1)]))]⟩,
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 0 (-1) (some (1, [(0, 1)])) (some (1, [])) (none) (some (1, [(4, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)])), (5, (4, [(1, 1), (2, 2), (3, 3), (6, 3)]))]⟩,
    ⟨[(0, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 0 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(3, 1), (6, 1), (9, 1)])) (none) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)])), (9, (1, [(2, 1), (10, 1)]))]⟩,
    ⟨[(0, false), (5, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (9, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(0, false), (6, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (9, 1)])) (some (2, [(3, 1), (6, 1), (9, 1)])) (some (1, [(8, 1), (10, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 0 1 (some (1, [(0, 1)])) (some (1, [])) (none) (some (1, [(4, 1)])) [(8, (1, [(3, 1), (8, 1)])), (12, (1, [(11, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 0 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(3, 1), (6, 1), (9, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(11, 1)]))]⟩,
    ⟨[(1, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(7, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(9, (1, [(10, 1)]))]⟩,
    ⟨[(1, false), (4, false)], ClauseCert.farkas [Term.elim 0 1 3 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [(2, 1), (3, 1)])) (some (1, [(3, 1), (8, 2)])) (some (1, [])) [(5, (1, [(10, 1)]))]⟩,
    ⟨[(1, false), (6, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 0 1 (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (none) (some (1, [(2, 1), (3, 1)])) [(8, (1, [(8, 1), (9, 1), (10, 1)])), (12, (1, [(0, 1), (10, 1)]))]⟩,
    ⟨[(1, true), (6, true)], ClauseCert.farkas [Term.elim 0 1 3 1] 1 1 (-1) (-1) (some (1, [(8, 1), (10, 1)])) (some (1, [(2, 1), (3, 1)])) (some (1, [(3, 1), (8, 2)])) (some (1, [])) [(3, (1, [(9, 1)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(9, (1, [(10, 1)]))]⟩,
    ⟨[(2, false), (5, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 0 (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 1)])) (none) [(4, (4, [(1, 1), (3, 2), (9, 3), (10, 2)])), (12, (1, [(0, 1), (10, 1)]))]⟩,
    ⟨[(2, true), (5, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 1 (-1) (-1) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(3, (1, [(9, 1)]))]⟩,
  ]

def ch28 : Chamber where
  id := 28
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, 2, 0, 0), 1), ((0, 0, -2, 0), -1), ((-2, -2, 0, 0), -1), ((-2, 0, -2, -2), -3)]
  atoms := [(12, 2), (10, 1), (6, 1), (9, 1), (5, 1)]
  W := 6
  clauses := [
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 0 (-1) (some (1, [(0, 1)])) (some (1, [])) (none) (some (1, [(4, 1)])) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)])), (5, (4, [(1, 1), (2, 2), (3, 3), (6, 3)]))]⟩,
    ⟨[(0, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 0 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(3, 1), (6, 1), (9, 1)])) (none) [(1, (4, [(1, 3), (2, 2), (3, 1), (6, 1)])), (9, (1, [(6, 1), (8, 1)]))]⟩,
    ⟨[(0, false), (3, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) (-1) (some (1, [])) (some (2, [(1, 1), (9, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(2, (1, [(7, 1)]))]⟩,
    ⟨[(0, false), (4, false)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) 1 (-1) 0 (some (1, [])) (some (2, [(1, 1), (9, 1)])) (some (2, [(3, 1), (6, 1), (9, 1)])) (none) [(2, (1, [(7, 1)])), (10, (1, [(6, 1), (8, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 0 1 (some (1, [(0, 1)])) (some (1, [])) (none) (some (1, [(4, 1)])) [(8, (1, [(3, 1), (8, 1)])), (12, (1, [(1, 1), (10, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 0 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(3, 1), (6, 1), (9, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(1, 1), (10, 1)]))]⟩,
    ⟨[(0, true), (3, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 1 (some (1, [])) (some (2, [(1, 1), (9, 1)])) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(4, 1)])) [(12, (1, [(10, 1)]))]⟩,
    ⟨[(0, true), (4, true)], ClauseCert.farkas [Term.elim 1 0 0 1] (-1) (-1) 1 0 (some (1, [])) (some (2, [(1, 1), (9, 1)])) (some (2, [(3, 1), (6, 1), (9, 1)])) (none) [(4, (1, [(8, 1)])), (12, (1, [(10, 1)]))]⟩,
    ⟨[(1, false), (4, false)], ClauseCert.farkas [Term.lit 0 1, Term.lit 1 1] (-1) (-1) 1 1 (some (2, [(1, 3), (2, 2), (3, 1), (6, 1)])) (some (1, [(7, 2)])) (some (1, [(8, 2)])) (some (1, [(3, 2), (8, 2)])) [(12, (1, [(6, 2), (9, 2)]))]⟩,
    ⟨[(1, true), (4, true)], ClauseCert.farkas [Term.lit 0 1, Term.lit 1 1] 1 1 (-1) (-1) (some (2, [(1, 3), (2, 2), (3, 1), (6, 1)])) (some (1, [(7, 2)])) (some (1, [(8, 2)])) (some (1, [(3, 2), (8, 2)])) [(3, (1, [(9, 2)]))]⟩,
    ⟨[(2, false), (3, false)], ClauseCert.farkas [Term.elim 0 1 1 1] (-1) (-1) 1 0 (some (2, [(1, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 1)])) (none) [(4, (2, [(1, 1), (3, 1), (6, 1), (9, 2)])), (12, (1, [(6, 1), (9, 1)]))]⟩,
    ⟨[(2, true), (3, true)], ClauseCert.farkas [Term.elim 0 1 2 1] 1 1 (-1) (-1) (some (2, [(1, 1), (3, 1), (6, 1)])) (some (1, [(2, 1)])) (some (1, [])) (some (1, [(3, 1), (8, 2)])) [(3, (1, [(9, 1)]))]⟩,
  ]

def ch29 : Chamber where
  id := 29
  hs := [((-2, 0, 0, 0), 0), ((2, -2, 0, 0), 0), ((0, 2, -2, 0), 0), ((0, 0, 2, -2), 0), ((0, 0, 0, 2), 2), ((-2, -2, -2, -2), -2), ((2, 2, 2, 2), 4), ((0, -2, 0, 0), -1)]
  atoms := [(12, 1), (10, 1), (6, 1)]
  W := 3
  clauses := [
    ⟨[(0, false), (1, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (7, 2)])) (some (1, [(4, 1)])) [(5, (4, [(1, 1), (2, 2), (3, 3), (6, 3)]))]⟩,
    ⟨[(0, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 1 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (2, [(0, 1), (3, 1), (6, 1), (7, 1)])) (some (1, [(2, 1), (3, 1), (7, 2)])) [(9, (1, [(2, 1), (6, 1), (7, 1)]))]⟩,
    ⟨[(0, true), (1, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) (-1) 1 (some (1, [(0, 1)])) (some (1, [])) (some (1, [(2, 1), (7, 2)])) (some (1, [(4, 1)])) [(8, (1, [(2, 1), (3, 1), (7, 1)]))]⟩,
    ⟨[(0, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 1 1] (-1) (-1) 1 (-1) (some (1, [(0, 1)])) (some (1, [])) (some (2, [(0, 1), (3, 1), (6, 1), (7, 1)])) (some (1, [(2, 1), (3, 1), (7, 2)])) [(4, (1, [(2, 1), (7, 1)]))]⟩,
    ⟨[(1, false), (2, false)], ClauseCert.farkas [Term.elim 1 0 2 1] 1 (-1) (-1) 1 (some (1, [(0, 1)])) (some (3, [(0, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 2), (3, 1), (7, 2)])) [(9, (1, [(6, 1), (7, 1)]))]⟩,
    ⟨[(1, true), (2, true)], ClauseCert.farkas [Term.elim 1 0 2 1] (-1) 1 (-1) (-1) (some (1, [(0, 1)])) (some (3, [(0, 1), (2, 2), (3, 1), (6, 1)])) (some (1, [])) (some (1, [(2, 2), (3, 1), (7, 2)])) [(2, (1, [(7, 1)]))]⟩,
  ]

def allChambers : List Chamber := [ch0, ch1, ch2, ch3, ch4, ch5, ch6, ch7, ch8, ch9, ch10, ch11, ch12, ch13, ch14, ch15, ch16, ch17, ch18, ch19, ch20, ch21, ch22, ch23, ch24, ch25, ch26, ch27, ch28, ch29]


/-! ## Part 10: Kernel Verification of All 30 Chambers and Decision Tree -/

lemma tree_ok : checkTree cutHS allChambers initHS theTree = true := by decide

lemma ch0_ok : checkChamber ch0 = true := by decide
lemma ch1_ok : checkChamber ch1 = true := by decide
lemma ch2_ok : checkChamber ch2 = true := by decide
lemma ch3_ok : checkChamber ch3 = true := by decide
lemma ch4_ok : checkChamber ch4 = true := by decide
lemma ch5_ok : checkChamber ch5 = true := by decide
lemma ch6_ok : checkChamber ch6 = true := by decide
lemma ch7_ok : checkChamber ch7 = true := by decide
lemma ch8_ok : checkChamber ch8 = true := by decide
lemma ch9_ok : checkChamber ch9 = true := by decide
lemma ch10_ok : checkChamber ch10 = true := by decide
lemma ch11_ok : checkChamber ch11 = true := by decide
lemma ch12_ok : checkChamber ch12 = true := by decide
lemma ch13_ok : checkChamber ch13 = true := by decide
lemma ch14_ok : checkChamber ch14 = true := by decide
lemma ch15_ok : checkChamber ch15 = true := by decide
lemma ch16_ok : checkChamber ch16 = true := by decide
lemma ch17_ok : checkChamber ch17 = true := by decide
lemma ch18_ok : checkChamber ch18 = true := by decide
lemma ch19_ok : checkChamber ch19 = true := by decide
lemma ch20_ok : checkChamber ch20 = true := by decide
lemma ch21_ok : checkChamber ch21 = true := by decide
lemma ch22_ok : checkChamber ch22 = true := by decide
lemma ch23_ok : checkChamber ch23 = true := by decide
lemma ch24_ok : checkChamber ch24 = true := by decide
lemma ch25_ok : checkChamber ch25 = true := by decide
lemma ch26_ok : checkChamber ch26 = true := by decide
lemma ch27_ok : checkChamber ch27 = true := by decide
lemma ch28_ok : checkChamber ch28 = true := by decide
lemma ch29_ok : checkChamber ch29 = true := by decide

lemma allChambers_ok : ∀ ch ∈ allChambers, checkChamber ch = true := by
  intro ch hch
  simp only [allChambers, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ch0_ok
  · exact ch1_ok
  · exact ch2_ok
  · exact ch3_ok
  · exact ch4_ok
  · exact ch5_ok
  · exact ch6_ok
  · exact ch7_ok
  · exact ch8_ok
  · exact ch9_ok
  · exact ch10_ok
  · exact ch11_ok
  · exact ch12_ok
  · exact ch13_ok
  · exact ch14_ok
  · exact ch15_ok
  · exact ch16_ok
  · exact ch17_ok
  · exact ch18_ok
  · exact ch19_ok
  · exact ch20_ok
  · exact ch21_ok
  · exact ch22_ok
  · exact ch23_ok
  · exact ch24_ok
  · exact ch25_ok
  · exact ch26_ok
  · exact ch27_ok
  · exact ch28_ok
  · exact ch29_ok

lemma round4_Delta2 {p : Fin 4 → ℝ}
    (hp0 : 0 ≤ p 0) (hp01 : p 0 ≤ p 1) (hp12 : p 1 ≤ p 2) (hp23 : p 2 ≤ p 3) (hp3 : p 3 ≤ 1)
    (hSlo : 1 ≤ p 0 + p 1 + p 2 + p 3) (hShi : p 0 + p 1 + p 2 + p 3 ≤ 2) :
    ∃ μ : (Fin 4 → Bool) → ℝ, GoodDist p μ := by
  have hinit : hsHolds initHS p := by
    intro h hh
    simp only [initHS, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [dot4]; push_cast; linarith only [hp0, hp01, hp12, hp23, hp3, hSlo, hShi]
  obtain ⟨ch, hch_mem, hch_hs⟩ := checkTree_sound initHS theTree hinit tree_ok
  have hp_bounds : ∀ d : Fin 4, 0 ≤ p d ∧ p d ≤ 1 := by
    intro d
    match d with
    | 0 => constructor <;> linarith only [hp0, hp01, hp12, hp23, hp3]
    | 1 => constructor <;> linarith only [hp0, hp01, hp12, hp23, hp3]
    | 2 => constructor <;> linarith only [hp0, hp01, hp12, hp23, hp3]
    | 3 => constructor <;> linarith only [hp0, hp01, hp12, hp23, hp3]
  exact ⟨chamberDist ch.atoms, checkChamber_sound hp_bounds hSlo hch_hs (allChambers_ok ch hch_mem)⟩

lemma round4_sorted {p : Fin 4 → ℝ}
    (hp0 : 0 ≤ p 0) (hp01 : p 0 ≤ p 1) (hp12 : p 1 ≤ p 2) (hp23 : p 2 ≤ p 3) (hp3 : p 3 ≤ 1)
    (hShi : p 0 + p 1 + p 2 + p 3 ≤ 2) :
    ∃ μ : (Fin 4 → Bool) → ℝ, GoodDist p μ := by
  rcases le_or_gt (p 0 + p 1 + p 2 + p 3) 1 with hS1 | hS1
  · have hp_bounds : ∀ d : Fin 4, 0 ≤ p d ∧ p d ≤ 1 := by
      intro d
      match d with
      | 0 => constructor <;> linarith only [hp0, hp01, hp12, hp23, hp3]
      | 1 => constructor <;> linarith only [hp0, hp01, hp12, hp23, hp3]
      | 2 => constructor <;> linarith only [hp0, hp01, hp12, hp23, hp3]
      | 3 => constructor <;> linarith only [hp0, hp01, hp12, hp23, hp3]
    exact round4_S_le_one hp_bounds hS1
  · exact round4_Delta2 hp0 hp01 hp12 hp23 hp3 (le_of_lt hS1) hShi

lemma round4_sum_le_two {p : Fin 4 → ℝ} (hp : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (hShi : p 0 + p 1 + p 2 + p 3 ≤ 2) :
    ∃ μ : (Fin 4 → Bool) → ℝ, GoodDist p μ := by
  let σ : Equiv.Perm (Fin 4) := Tuple.sort p
  have hmono : Monotone (p ∘ σ) := Tuple.monotone_sort p
  have hsum : (p ∘ σ) 0 + (p ∘ σ) 1 + (p ∘ σ) 2 + (p ∘ σ) 3 ≤ 2 := by
    have heq : ∑ i : Fin 4, (p ∘ σ) i = ∑ i : Fin 4, p i := Equiv.sum_comp σ p
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
    linarith only [heq, hShi]
  obtain ⟨μ, hμ⟩ := round4_sorted
    (hp (σ 0)).1 (hmono (by decide : (0 : Fin 4) ≤ 1))
    (hmono (by decide : (1 : Fin 4) ≤ 2)) (hmono (by decide : (2 : Fin 4) ≤ 3))
    (hp (σ 3)).2 hsum
  exact ⟨fun b => μ (b ∘ σ), goodDist_perm σ hμ⟩

lemma round4_all {p : Fin 4 → ℝ} (hp : ∀ d, 0 ≤ p d ∧ p d ≤ 1) :
    ∃ μ : (Fin 4 → Bool) → ℝ, GoodDist p μ := by
  rcases le_or_gt (p 0 + p 1 + p 2 + p 3) 2 with hle | hgt
  · exact round4_sum_le_two hp hle
  · have hp' : ∀ d, 0 ≤ 1 - p d ∧ 1 - p d ≤ 1 := fun d => ⟨by linarith only [(hp d).2], by linarith only [(hp d).1]⟩
    have hle' : (1 - p 0) + (1 - p 1) + (1 - p 2) + (1 - p 3) ≤ 2 := by linarith only [hgt]
    obtain ⟨μ, hμ⟩ := round4_sum_le_two hp' hle'
    exact ⟨fun b => μ (fun i => !(b i)), goodDist_flip hμ⟩

open Classical in
/-- Probabilistic pigeonhole: from `round4_all`, there exists `b` closing at least 3 of 4 rows. -/
lemma round4_three_of_four {p : Fin 4 → ℝ} (hp : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    (V : Fin 4 → Fin 4 → ℝ) (hV : ∀ k j, 0 ≤ V k j ∧ V k j ≤ 1) :
    ∃ b : Fin 4 → Bool,
      3 ≤ (Finset.univ.filter (fun j : Fin 4 => |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2)).card := by
  obtain ⟨μ, hμ_nn, hμ_pos, hμ_prob⟩ := round4_all hp
  have hrow : ∀ j : Fin 4,
      ∑ b : Fin 4 → Bool, μ b <
      2 * ∑ b : Fin 4 → Bool, if |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2 then μ b else 0 := by
    intro j
    rw [← Finset.sum_filter]
    exact hμ_prob (fun k => V k j) (fun k => hV k j)
  have hsum_rows :
      ∑ j : Fin 4, ∑ b : Fin 4 → Bool, μ b <
      ∑ j : Fin 4, (2 * ∑ b : Fin 4 → Bool, if |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2 then μ b else 0) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hrow j
  have hlhs : ∑ j : Fin 4, ∑ b : Fin 4 → Bool, μ b = 4 * ∑ b : Fin 4 → Bool, μ b := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hrhs :
      ∑ j : Fin 4, (2 * ∑ b : Fin 4 → Bool, if |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2 then μ b else 0) =
      2 * ∑ b : Fin 4 → Bool, μ b *
        ((Finset.univ.filter (fun j : Fin 4 => |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2)).card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hlhs, hrhs] at hsum_rows
  have hex : ∃ b : Fin 4 → Bool,
      2 < ((Finset.univ.filter (fun j : Fin 4 => |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hle : ∑ b : Fin 4 → Bool, μ b *
        ((Finset.univ.filter (fun j : Fin 4 => |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2)).card : ℝ) ≤
        ∑ b : Fin 4 → Bool, μ b * 2 :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hall b) (hμ_nn b)
    rw [← Finset.sum_mul] at hle
    linarith only [hsum_rows, hle]
  rcases hex with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  have hnat : 2 < (Finset.univ.filter (fun j : Fin 4 => |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2)).card := by
    exact_mod_cast hb
  omega

open Classical in
/-- Final theorem matching `OMA.S_mo_315041.main` exactly! -/
theorem main_proof : ∀ (n : ℕ) (v : Fin n → Fin 4 → ℝ),
    (∀ i j, 0 < v i j ∧ v i j ≤ 1) →
    ∃ X : Finset (Fin n),
      3 ≤ (Finset.univ.filter (fun j : Fin 4 =>
        |(∑ i ∈ X, v i j) - (∑ i ∈ Xᶜ, v i j)| ≤ 1)).card := by
  intro n v hv
  obtain ⟨x, hx_feas, hx_card⟩ := exists_vertex_feas v
  let F : Finset (Fin n) := freeSet x
  let eF : F ≃ Fin F.card := (Fintype.equivFin F).trans (finCongr (Fintype.card_coe F))
  let slot : F → Fin 4 := fun i => Fin.castLE hx_card (eF i)
  have hslot_inj : Function.Injective slot := by
    intro a b hab
    exact eF.injective (Fin.castLE_injective hx_card hab)
  let p : Fin 4 → ℝ := fun k =>
    if h : ∃ i : F, slot i = k then (1 + x (Classical.choose h).1) / 2 else 0
  let V : Fin 4 → Fin 4 → ℝ := fun k j =>
    if h : ∃ i : F, slot i = k then v (Classical.choose h).1 j else 0
  have hp_bounds : ∀ k : Fin 4, 0 ≤ p k ∧ p k ≤ 1 := by
    intro k; dsimp only [p]
    split_ifs with h
    · have hxi := hx_feas.1 (Classical.choose h).1
      constructor <;> linarith only [hxi.1, hxi.2]
    · norm_num
  have hV_bounds : ∀ k j : Fin 4, 0 ≤ V k j ∧ V k j ≤ 1 := by
    intro k j; dsimp only [V]
    split_ifs with h
    · have hvj := hv (Classical.choose h).1 j
      exact ⟨le_of_lt hvj.1, hvj.2⟩
    · norm_num
  obtain ⟨b, hb_card⟩ := round4_three_of_four hp_bounds V hV_bounds
  let X : Finset (Fin n) := Finset.univ.filter fun i =>
    if h : i ∈ F then b (slot ⟨i, h⟩) = true else x i = 1
  refine ⟨X, ?_⟩
  have hdiff_eq : ∀ j : Fin 4,
      (∑ i ∈ X, v i j) - (∑ i ∈ Xᶜ, v i j) = 2 * err4 b p (fun k => V k j) := by
    intro j
    have hX_sum : (∑ i ∈ X, v i j) - (∑ i ∈ Xᶜ, v i j) =
        ∑ i : Fin n, (if i ∈ X then (1 : ℝ) else -1) * v i j := by
      have h1 : ∑ i : Fin n, (if i ∈ X then (1 : ℝ) else -1) * v i j =
          (∑ i : Fin n, if i ∈ X then v i j else 0) - (∑ i : Fin n, if i ∉ X then v i j else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [h1, ← Finset.sum_filter, ← Finset.sum_filter]
      have hf1 : Finset.univ.filter (fun i => i ∈ X) = X := by ext i; simp
      have hf2 : Finset.univ.filter (fun i => i ∉ X) = Xᶜ := by ext i; simp
      rw [hf1, hf2]
    rw [hX_sum]
    have hsub0 : ∑ i : Fin n, (if i ∈ X then (1 : ℝ) else -1) * v i j =
        ∑ i : Fin n, ((if i ∈ X then (1 : ℝ) else -1) - x i) * v i j := by
      have := hx_feas.2 j
      have hrew : ∑ i : Fin n, ((if i ∈ X then (1 : ℝ) else -1) - x i) * v i j =
          (∑ i : Fin n, (if i ∈ X then (1 : ℝ) else -1) * v i j) - ∑ i : Fin n, x i * v i j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, this, sub_zero]
    rw [hsub0]
    have hterm_zero : ∀ i : Fin n, i ∉ F → ((if i ∈ X then (1 : ℝ) else -1) - x i) * v i j = 0 := by
      intro i hiF
      have hge1 : 1 ≤ |x i| := by
        by_contra hlt
        exact hiF (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hlt⟩)
      have hxi := hx_feas.1 i
      have hcases : x i = 1 ∨ x i = -1 := by
        rcases le_abs.mp hge1 with h1 | h1
        · left; linarith only [h1, hxi.2]
        · right; linarith only [h1, hxi.1]
      have hmem : i ∈ X ↔ x i = 1 := by
        simp [X, hiF]
      rcases hcases with h1 | hm1
      · have : i ∈ X := hmem.mpr h1
        simp [this, h1]
      · have : i ∉ X := fun h => by have := hmem.mp h; linarith only [this, hm1]
        simp [this, hm1]
    have hsum_F : ∑ i : Fin n, ((if i ∈ X then (1 : ℝ) else -1) - x i) * v i j =
        ∑ i : F, ((if b (slot i) = true then (1 : ℝ) else -1) - x i.1) * v i.1 j := by
      have h1 : ∑ i : Fin n, ((if i ∈ X then (1 : ℝ) else -1) - x i) * v i j =
          ∑ i ∈ F, ((if i ∈ X then (1 : ℝ) else -1) - x i) * v i j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ F) fun i _ hiF => hterm_zero i hiF
      rw [h1, ← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem : i.1 ∈ X ↔ b (slot i) = true := by simp [X, i.2]
      by_cases hb : b (slot i) = true
      · simp [hmem.mpr hb, hb]
      · simp [mt hmem.mp hb, hb]
    rw [hsum_F]
    unfold err4
    rw [Finset.mul_sum]
    have hsum_img : ∑ k : Fin 4, 2 * (((if b k then (1 : ℝ) else 0) - p k) * V k j) =
        ∑ k ∈ Finset.univ.image slot, 2 * (((if b k then (1 : ℝ) else 0) - p k) * V k j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hno : ¬ ∃ i : F, slot i = k := by
        rintro ⟨i, rfl⟩
        exact hk (Finset.mem_image_of_mem slot (Finset.mem_univ i))
      have hV0 : V k j = 0 := dif_neg hno
      rw [hV0]
      ring
    rw [hsum_img, Finset.sum_image (fun a _ b _ hab => hslot_inj hab)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hex : ∃ i' : F, slot i' = slot i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hslot_inj (Classical.choose_spec hex)
    have hpi : p (slot i) = (1 + x i.1) / 2 := by
      dsimp only [p]; rw [dif_pos hex, hch]
    have hVi : V (slot i) j = v i.1 j := by
      dsimp only [V]; rw [dif_pos hex, hch]
    rw [hpi, hVi]
    cases b (slot i) <;> simp <;> ring
  have hfilt_eq :
      Finset.univ.filter (fun j : Fin 4 => |(∑ i ∈ X, v i j) - (∑ i ∈ Xᶜ, v i j)| ≤ 1) =
      Finset.univ.filter (fun j : Fin 4 => |err4 b p (fun k => V k j)| ≤ (1 : ℝ) / 2) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiff_eq j, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith only [h]
  rw [hfilt_eq]
  exact hb_card

end OMA.Mo315041

theorem OMA.solution : type_of% @OMA.S_mo_315041.main :=
  OMA.Mo315041.main_proof
