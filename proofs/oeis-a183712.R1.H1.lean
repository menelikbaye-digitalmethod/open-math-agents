import OMAReductions.R_oeis_a183712_R1

-- Reused from the merged proof file proofs/oeis-a183712.lean of this repository (Apache 2.0): that file proves the
-- target of this reduction, and this step is a direct consequence of it.
import Mathlib

namespace OMA.Helpers_a183712
open OMA.S_oeis_a183712

/-! Iterating a transfer matrix -/

section Gen
variable {K : ℕ} (M : Fin K → Fin K → ℤ)

def stepF (v : Fin K → ℤ) : Fin K → ℤ := fun j => ∑ i, M i j * v i

def itF : ℕ → (Fin K → ℤ) → (Fin K → ℤ)
  | 0, v => v
  | n + 1, v => stepF M (itF n v)

theorem itF_add (m n : ℕ) (v : Fin K → ℤ) : itF M (m + n) v = itF M m (itF M n v) := by
  induction m with
  | zero => simp [itF]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [itF, ih]

theorem itF_lin (n : ℕ) (v : Fin K → ℤ) (j : Fin K) :
    itF M n v j = ∑ i, v i * itF M n (Pi.single i 1) j := by
  induction n generalizing j with
  | zero =>
    simp only [itF, Pi.single_apply]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  | succ n ih =>
    simp only [itF, stepF]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring

def stepL (v : List ℤ) : List ℤ := (List.finRange K).map fun j => ∑ i : Fin K, M i j * v.getD i 0

def itL : ℕ → List ℤ → List ℤ
  | 0, v => v
  | n + 1, v => stepL M (itL n v)

theorem getD_map_finRange (g : Fin K → ℤ) (j : Fin K) :
    ((List.finRange K).map g).getD j 0 = g j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem itL_eq (n : ℕ) (v : List ℤ) (j : Fin K) :
    (itL M n v).getD j 0 = itF M n (fun i => v.getD i 0) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [itL, itF, stepL, stepF]
    rw [getD_map_finRange]
    simp_rw [ih]

def basisL (i : Fin K) : List ℤ := (List.finRange K).map fun k => if k = i then 1 else 0

theorem basisL_getD (i k : Fin K) : (basisL i).getD k 0 = (Pi.single i (1 : ℤ) : Fin K → ℤ) k := by
  unfold basisL
  rw [getD_map_finRange, Pi.single_apply]

def stepR (g : Fin K → ℤ) : Fin K → ℤ := fun i => ∑ j, M i j * g j

def itR : ℕ → (Fin K → ℤ) → (Fin K → ℤ)
  | 0, g => g
  | t + 1, g => itR t (stepR M g)

theorem adj (t : ℕ) : ∀ (f v : Fin K → ℤ), ∑ j, f j * itF M t v j = ∑ i, itR M t f i * v i := by
  induction t with
  | zero => intro f v; rfl
  | succ t ih =>
    intro f v
    rw [show itR M (t + 1) f = itR M t (stepR M f) from rfl, ← ih]
    simp only [itF, stepF, stepR, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

def stepRL (g : List ℤ) : List ℤ := (List.finRange K).map fun i => ∑ j : Fin K, M i j * g.getD j 0

def itRL : ℕ → List ℤ → List ℤ
  | 0, g => g
  | t + 1, g => itRL t (stepRL M g)

theorem itRL_eq (t : ℕ) : ∀ (g : List ℤ) (i : Fin K), (itRL M t g).getD i 0 = itR M t (fun j => g.getD j 0) i := by
  induction t with
  | zero => intro g i; rfl
  | succ t ih =>
    intro g i
    rw [show itRL M (t + 1) g = itRL M t (stepRL M g) from rfl, ih]
    show itR M t _ i = itR M t (stepR M _) i
    congr 1
    funext j
    rw [stepRL, getD_map_finRange]
    rfl

/-- the row vector of the recurrence `Σ_l cs_l u(n + m + l) = 0` -/
def chkL (cs fL : List ℤ) (m : ℕ) : Bool :=
  (List.finRange K).all fun i => (∑ l ∈ Finset.range cs.length, cs.getD l 0 * (itRL M (m + l) fL).getD i 0) == 0

theorem rec_of_check (cs fL : List ℤ) (m : ℕ) (h : chkL M cs fL m = true) (v : Fin K → ℤ) (n : ℕ) :
    ∑ l ∈ Finset.range cs.length, cs.getD l 0 * (∑ j : Fin K, fL.getD (j : ℕ) 0 * itF M (n + m + l) v j) = 0 := by
  unfold chkL at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, itRL_eq] at h
  have e : ∀ l, ∑ j : Fin K, fL.getD (j : ℕ) 0 * itF M (n + m + l) v j =
      ∑ i, itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i * itF M n v i := by
    intro l; rw [show n + m + l = (m + l) + n by omega, itF_add, adj]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := h i
  calc ∑ l ∈ Finset.range cs.length, cs.getD l 0 * (itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i * itF M n v i)
      = (∑ l ∈ Finset.range cs.length, cs.getD l 0 * itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i) * itF M n v i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    _ = 0 := by rw [this, zero_mul]

end Gen

/-! Rows and the transfer matrix -/

def rowOf (i : Fin 125) : Fin 3 → Fin 5 := fun j => ⟨(i / 5 ^ (j : ℕ)) % 5, Nat.mod_lt _ (by norm_num)⟩

theorem rowOf_inj : ∀ i j : Fin 125, rowOf i = rowOf j → i = j := by decide +kernel

theorem rowOf_surj : ∀ r : Fin 3 → Fin 5, ∃ i, rowOf i = r := by decide +kernel

abbrev Ok {n : ℕ} (x : Fin (n + 1) → Fin 3 → Fin 5) : Prop := ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)

def cntR (n : ℕ) (i : Fin 125) : ℕ :=
  (Finset.univ.filter fun x : Fin (n + 1) → Fin 3 → Fin 5 => Ok x ∧ x (Fin.last n) = rowOf i).card

theorem collapse (r : Fin 3 → Fin 5) (g : Fin 125 → ℕ) :
    ∑ i : Fin 125, (if r = rowOf i then g i else 0) = g (Classical.choose (rowOf_surj r)) := by
  have hc := Classical.choose_spec (rowOf_surj r)
  rw [Finset.sum_eq_single (Classical.choose (rowOf_surj r))]
  · rw [if_pos hc.symm]
  · intro i _ hi; rw [if_neg (fun h => hi (rowOf_inj _ _ (hc.trans h)).symm)]
  · simp

theorem N_cnt (n : ℕ) : N n = ∑ i, cntR n i := by
  unfold N cntR
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := collapse (x (Fin.last n)) (fun _ => if Ok x then 1 else 0)
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : Ok x <;> by_cases h2 : x (Fin.last n) = rowOf i <;> simp [h1, h2]

theorem ok_snoc {n : ℕ} (x : Fin (n + 1) → Fin 3 → Fin 5) (r : Fin 3 → Fin 5) :
    Ok (Fin.snoc x r : Fin (n + 2) → Fin 3 → Fin 5) ↔ Ok x ∧ BlockOK (x (Fin.last n)) r := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h (Fin.castSucc i)
      rwa [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc] at this
    · have := h (Fin.last n)
      rwa [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] at this
  · rintro ⟨h1, h2⟩ i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact h1 i'
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact h2

def Mn (i j : Fin 125) : ℕ := if BlockOK (rowOf i) (rowOf j) then 1 else 0

def succL : List (List ℕ) := [[], [], [], [], [], [88, 89, 113, 114, 119], [], [], [], [88, 113], [119], [115, 119], [], [], [], [36], [], [], [], [35, 36], [36, 41, 42, 66, 67], [42, 67], [], [], [], [], [67, 72, 73, 97, 98], [73, 98], [], [], [], [], [], [], [], [19, 119], [15, 19, 20, 115, 119], [], [], [], [], [20], [20, 21], [], [], [66, 67], [67], [], [], [], [], [97, 98], [98], [], [], [], [], [78, 79, 98, 103, 104], [79, 104], [], [], [], [], [], [], [], [20, 45], [20, 21, 26, 45, 46], [], [], [], [], [26], [26, 27], [], [], [], [], [57], [57, 58], [], [], [103, 104], [104], [], [], [], [], [5, 9, 104, 105, 109], [5, 105], [], [], [], [], [], [], [], [26, 51], [26, 27, 51, 52, 57], [], [], [], [], [57, 82], [57, 58, 82, 83, 88], [88, 89], [], [], [], [88], [], [], [], [5, 9], [5], [11, 36], [], [], [], [5, 10, 11, 35, 36], [], [], [], [], []]

theorem succ_eq0 : ∀ i : Fin 25, ∀ j : Fin 125, (BlockOK (rowOf ⟨i + 0, by omega⟩) (rowOf j)) ↔ (j : ℕ) ∈ succL.getD (i + 0) [] := by decide +kernel

theorem succ_eq1 : ∀ i : Fin 25, ∀ j : Fin 125, (BlockOK (rowOf ⟨i + 25, by omega⟩) (rowOf j)) ↔ (j : ℕ) ∈ succL.getD (i + 25) [] := by decide +kernel

theorem succ_eq2 : ∀ i : Fin 25, ∀ j : Fin 125, (BlockOK (rowOf ⟨i + 50, by omega⟩) (rowOf j)) ↔ (j : ℕ) ∈ succL.getD (i + 50) [] := by decide +kernel

theorem succ_eq3 : ∀ i : Fin 25, ∀ j : Fin 125, (BlockOK (rowOf ⟨i + 75, by omega⟩) (rowOf j)) ↔ (j : ℕ) ∈ succL.getD (i + 75) [] := by decide +kernel

theorem succ_eq4 : ∀ i : Fin 25, ∀ j : Fin 125, (BlockOK (rowOf ⟨i + 100, by omega⟩) (rowOf j)) ↔ (j : ℕ) ∈ succL.getD (i + 100) [] := by decide +kernel

theorem succ_eq (i j : Fin 125) : BlockOK (rowOf i) (rowOf j) ↔ (j : ℕ) ∈ succL.getD i [] := by
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i < 25
  · have := succ_eq0 ⟨i - 0, by omega⟩ j
    simp only [show i - 0 + 0 = i by omega] at this
    exact this
  by_cases h1 : i < 50
  · have := succ_eq1 ⟨i - 25, by omega⟩ j
    simp only [show i - 25 + 25 = i by omega] at this
    exact this
  by_cases h2 : i < 75
  · have := succ_eq2 ⟨i - 50, by omega⟩ j
    simp only [show i - 50 + 50 = i by omega] at this
    exact this
  by_cases h3 : i < 100
  · have := succ_eq3 ⟨i - 75, by omega⟩ j
    simp only [show i - 75 + 75 = i by omega] at this
    exact this
  by_cases h4 : i < 125
  · have := succ_eq4 ⟨i - 100, by omega⟩ j
    simp only [show i - 100 + 100 = i by omega] at this
    exact this
  omega

def Mw (i j : Fin 125) : ℤ := if (j : ℕ) ∈ succL.getD i [] then 1 else 0

theorem cntR_succ (n : ℕ) (j : Fin 125) : cntR (n + 1) j = ∑ i, Mn i j * cntR n i := by
  unfold cntR
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 3 → Fin 5) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (rowOf j)]
  · have e : ∀ x : Fin (n + 1) → Fin 3 → Fin 5,
        (if Ok ((Fin.snocEquiv fun _ => Fin 3 → Fin 5) (rowOf j, x)) ∧
            (Fin.snocEquiv fun _ => Fin 3 → Fin 5) (rowOf j, x) (Fin.last (n + 1)) = rowOf j then 1 else 0) =
          ∑ i : Fin 125, Mn i j * (if Ok x ∧ x (Fin.last n) = rowOf i then 1 else 0) := by
      intro x
      show (if Ok (Fin.snoc x (rowOf j) : Fin (n + 2) → Fin 3 → Fin 5) ∧
          (Fin.snoc x (rowOf j) : Fin (n + 2) → Fin 3 → Fin 5) (Fin.last (n + 1)) = rowOf j then 1 else 0) = _
      simp only [ok_snoc, Fin.snoc_last, and_true]
      have := collapse (x (Fin.last n)) (fun i => Mn i j * (if Ok x then 1 else 0))
      rw [show (∑ i : Fin 125, Mn i j * (if Ok x ∧ x (Fin.last n) = rowOf i then 1 else 0)) =
          ∑ i : Fin 125, (if x (Fin.last n) = rowOf i then Mn i j * (if Ok x then 1 else 0) else 0) from
        Finset.sum_congr rfl fun i _ => by
          by_cases h1 : Ok x <;> by_cases h2 : x (Fin.last n) = rowOf i <;> simp [h1, h2]]
      rw [this]
      have hc := Classical.choose_spec (rowOf_surj (x (Fin.last n)))
      unfold Mn
      rw [hc]
      by_cases h1 : Ok x
      · by_cases h3 : BlockOK (x (Fin.last n)) (rowOf j)
        · rw [if_pos ⟨h1, h3⟩, if_pos h3, if_pos h1]
        · rw [if_neg (fun h => h3 h.2), if_neg h3, zero_mul]
      · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero]
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    show ¬ (Ok (Fin.snoc x r : Fin (n + 2) → Fin 3 → Fin 5) ∧
      (Fin.snoc x r : Fin (n + 2) → Fin 3 → Fin 5) (Fin.last (n + 1)) = rowOf j)
    rw [Fin.snoc_last]
    exact fun h => hr h.2
  · simp

theorem cntR_zero : ∀ i : Fin 125, cntR 0 i = 1 := by decide +kernel

def onesL : List ℤ := (List.finRange 125).map fun _ => 1

theorem ones_get : ∀ i : Fin 125, onesL.getD i 0 = 1 := by decide +kernel

def v1 : Fin 125 → ℤ := fun i => onesL.getD i 0

theorem cntR_it (n : ℕ) : (fun i => (cntR n i : ℤ)) = itF Mw n v1 := by
  induction n with
  | zero => funext i; rw [cntR_zero]; show ((1 : ℕ) : ℤ) = onesL.getD i 0; rw [ones_get]; rfl
  | succ n ih =>
    funext j
    show (cntR (n + 1) j : ℤ) = ∑ i, Mw i j * itF Mw n v1 i
    rw [← ih, cntR_succ]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Mn Mw
    by_cases h : BlockOK (rowOf i) (rowOf j)
    · rw [if_pos h, if_pos ((succ_eq i j).mp h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h ((succ_eq i j).mpr h'))]; rfl

theorem N_it (n : ℕ) : (N n : ℤ) = ∑ j : Fin 125, onesL.getD (j : ℕ) 0 * itF Mw n v1 j := by
  rw [N_cnt]; push_cast; rw [← cntR_it]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ones_get, one_mul]

theorem chkN : chkL Mw [1, -1, -3, 1] onesL 1 = true := by decide +kernel

theorem recN (t : ℕ) : (N (t + 4) : ℤ) = 3 * N (t + 3) + N (t + 2) - N (t + 1) := by
  have := rec_of_check Mw [1, -1, -3, 1] onesL 1 chkN v1 t
  simp only [← N_it] at this
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero] at this
  simp only [List.getD_cons_zero, List.getD_cons_succ] at this
  rw [show t + 1 + 0 = t + 1 by omega, show t + 1 + 1 = t + 2 by omega, show t + 1 + 2 = t + 3 by omega,
    show t + 1 + 3 = t + 4 by omega] at this
  linarith

theorem N_val (n : ℕ) : (N n : ℤ) = ∑ j : Fin 125, onesL.getD (j : ℕ) 0 * (itL Mw n onesL).getD j 0 := by
  rw [N_it]; refine Finset.sum_congr rfl fun j _ => ?_; rw [itL_eq]; rfl

theorem N1 : (N 1 : ℤ) = 100 := by rw [N_val]; decide +kernel
theorem N2 : (N 2 : ℤ) = 340 := by rw [N_val]; decide +kernel
theorem N3 : (N 3 : ℤ) = 1080 := by rw [N_val]; decide +kernel

open Filter Topology in
set_option maxHeartbeats 1000000 in
theorem asym (b : ℕ → ℝ) (h0 : b 0 = 5) (h1 : b 1 = 17) (h2 : b 2 = 54)
    (hrec : ∀ t, b (t + 3) = 3 * b (t + 2) + b (t + 1) - b t) :
    ∃ k c : ℝ, IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k ∧
      IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c ∧
      Tendsto (fun n : ℕ => b n / k ^ (n + 1)) atTop (𝓝 c) := by
  -- the dominant root
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ : ∃ r ∈ Set.Icc (3.2 : ℝ) 3.25, r ^ 3 - 3 * r ^ 2 - r + 1 = 0 := by
    have hc : ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) (Set.Icc 3.2 3.25) := by fun_prop
    have := intermediate_value_Icc (by norm_num : (3.2 : ℝ) ≤ 3.25) hc
    exact this ⟨by norm_num, by norm_num⟩
  set D := -3 * r ^ 2 + 6 * r + 13 with hD
  have hDpos : 0 < D := by nlinarith
  set s := Real.sqrt D with hs
  have hss : s ^ 2 = D := Real.sq_sqrt hDpos.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg D
  have hDl : 0.81 < D := by nlinarith
  have hDu : D < 1.48 := by nlinarith
  have hsl : 0.9 < s := by nlinarith
  have hsu : s < 1.22 := by nlinarith
  set r2 := (3 - r + s) / 2 with hr2d
  set r3 := (3 - r - s) / 2 with hr3d
  -- the other roots
  have Q : ∀ x : ℝ, x ^ 3 - 3 * x ^ 2 - x + 1 = (x - r) * (x - r2) * (x - r3) := by
    intro x; simp only [hr2d, hr3d]; linear_combination (x / 4 - r / 4) * hss + hr
  have hr2l : 0.3 < r2 := by simp only [hr2d]; linarith
  have hr2u : r2 < 0.52 := by simp only [hr2d]; linarith
  have hr3l : -0.75 < r3 := by simp only [hr3d]; linarith
  have hr3u : r3 < -0.5 := by simp only [hr3d]; linarith
  have root : ∀ y : ℝ, y = r ∨ y = r2 ∨ y = r3 → ∀ t : ℕ, y ^ (t + 3) = 3 * y ^ (t + 2) + y ^ (t + 1) - y ^ t := by
    intro y hy t
    have h3 : y ^ 3 - 3 * y ^ 2 - y + 1 = 0 := by
      rw [Q]; rcases hy with rfl | rfl | rfl <;> ring
    have : y ^ (t + 3) - 3 * y ^ (t + 2) - y ^ (t + 1) + y ^ t = y ^ t * (y ^ 3 - 3 * y ^ 2 - y + 1) := by ring
    rw [h3, mul_zero] at this; linarith
  have d12 : r - r2 ≠ 0 := by linarith
  have d13 : r - r3 ≠ 0 := by linarith
  have d23 : r2 - r3 ≠ 0 := by linarith
  set A := (b 2 - (r2 + r3) * b 1 + r2 * r3 * b 0) / ((r - r2) * (r - r3)) with hA
  set B := (b 2 - (r + r3) * b 1 + r * r3 * b 0) / ((r2 - r) * (r2 - r3)) with hB
  set C := (b 2 - (r + r2) * b 1 + r * r2 * b 0) / ((r3 - r) * (r3 - r2)) with hC
  have closed : ∀ t, b t = A * r ^ t + B * r2 ^ t + C * r3 ^ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | ht
      · simp only [hA, hB, hC, pow_zero, mul_one]
        have : r2 - r ≠ 0 := by linarith
        have : r3 - r ≠ 0 := by linarith
        have : r3 - r2 ≠ 0 := by linarith
        field_simp
        ring
      · simp only [hA, hB, hC, pow_one]
        have : r2 - r ≠ 0 := by linarith
        have : r3 - r ≠ 0 := by linarith
        have : r3 - r2 ≠ 0 := by linarith
        field_simp
        ring
      · simp only [hA, hB, hC]
        have : r2 - r ≠ 0 := by linarith
        have : r3 - r ≠ 0 := by linarith
        have : r3 - r2 ≠ 0 := by linarith
        field_simp
        ring
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + 3 := ⟨t - 3, by omega⟩
        rw [hrec u, ih u (by omega), ih (u + 1) (by omega), ih (u + 2) (by omega),
          root r (Or.inl rfl) u, root r2 (Or.inr (Or.inl rfl)) u, root r3 (Or.inr (Or.inr rfl)) u]
        ring
  have hrpos : 0 < r := by linarith
  have hsum : r2 + r3 = 3 - r := by simp only [hr2d, hr3d]; ring
  have hprod : r2 * r3 = r ^ 2 - 3 * r - 1 := by simp only [hr2d, hr3d]; nlinarith [hss]
  have hden : (r - r2) * (r - r3) = 3 * r ^ 2 - 6 * r - 1 := by nlinarith [hsum, hprod]
  have hden0 : 0 < 3 * r ^ 2 - 6 * r - 1 := by nlinarith
  clear_value r2 r3 s D
  have hAv : A = (5 * r ^ 2 + 2 * r - 2) / (3 * r ^ 2 - 6 * r - 1) := by
    rw [hA, hden, hsum, hprod, h0, h1, h2]; congr 1; ring
  have key : 148 * (5 * r ^ 2 + 2 * r - 2) ^ 3 - 296 * (5 * r ^ 2 + 2 * r - 2) ^ 2 * (r * (3 * r ^ 2 - 6 * r - 1)) +
      90 * (5 * r ^ 2 + 2 * r - 2) * (r * (3 * r ^ 2 - 6 * r - 1)) ^ 2 - (r * (3 * r ^ 2 - 6 * r - 1)) ^ 3 = 0 := by
    linear_combination (-27 * r ^ 6 + 4131 * r ^ 5 - 24711 * r ^ 4 - 19327 * r ^ 3 + 9884 * r ^ 2 + 3552 * r - 1184) * hr
  have hcv : A / r = (5 * r ^ 2 + 2 * r - 2) / (r * (3 * r ^ 2 - 6 * r - 1)) := by
    rw [hAv, div_div]; congr 1; ring
  have hdenr : 0 < r * (3 * r ^ 2 - 6 * r - 1) := mul_pos hrpos hden0
  have gc : 148 * (A / r) ^ 3 - 296 * (A / r) ^ 2 + 90 * (A / r) - 1 = 0 := by
    rw [hcv]
    have hne : r * (3 * r ^ 2 - 6 * r - 1) ≠ 0 := hdenr.ne'
    generalize (5 * r ^ 2 + 2 * r - 2) = n at key ⊢
    generalize r * (3 * r ^ 2 - 6 * r - 1) = d at key hne ⊢
    field_simp
    linear_combination key
  refine ⟨r, A / r, ⟨hr, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩, ?_⟩
  · simp only [Set.mem_setOf_eq] at hx
    rw [Q] at hx
    rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h | h <;> linarith
    · linarith
  · exact gc
  · simp only [Set.mem_setOf_eq] at hx
    set c := A / r with hcd
    have hc0 : 148 * c ^ 3 - 296 * c ^ 2 + 90 * c - 1 = 0 := gc
    have hcl : 1.5 ≤ c := by
      rw [hcv, le_div_iff₀ hdenr]
      have e1 : 1.5 * (r * (3 * r ^ 2 - 6 * r - 1)) = 4.5 * r ^ 2 + 3 * r - 4.5 := by linear_combination 4.5 * hr
      rw [e1]
      linarith [sq_nonneg (r - 1)]
    by_contra hxc
    push_neg at hxc
    have hfac : 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 - (148 * c ^ 3 - 296 * c ^ 2 + 90 * c - 1) =
        (x - c) * (148 * x ^ 2 + (148 * c - 296) * x + (148 * c ^ 2 - 296 * c + 90)) := by ring
    rw [hx, hc0, sub_zero] at hfac
    have hpos : 0 < (x - c) * (148 * x ^ 2 + (148 * c - 296) * x + (148 * c ^ 2 - 296 * c + 90)) := by
      apply mul_pos (by linarith)
      have k1 : 0 < (x - c) * (x + 2 * c - 2) := mul_pos (by linarith) (by linarith)
      have k2 : 1.5 * c ≤ c * c := by nlinarith
      have k3 : 148 * x ^ 2 + (148 * c - 296) * x + (148 * c ^ 2 - 296 * c + 90) =
          148 * ((x - c) * (x + 2 * c - 2)) + (444 * (c * c) - 592 * c + 90) := by ring
      rw [k3]
      nlinarith
    linarith
  · have hq2 : |r2 / r| < 1 := by
      rw [abs_div, abs_of_pos hrpos, div_lt_one hrpos, abs_lt]; constructor <;> linarith
    have hq3 : |r3 / r| < 1 := by
      rw [abs_div, abs_of_pos hrpos, div_lt_one hrpos, abs_lt]; constructor <;> linarith
    have e : ∀ n : ℕ, b n / r ^ (n + 1) = A / r + B / r * (r2 / r) ^ n + C / r * (r3 / r) ^ n := by
      intro n
      rw [closed n, div_pow, div_pow, pow_succ]
      field_simp
    simp only [e]
    have := ((tendsto_const_nhds (x := A / r)).add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq2).const_mul (B / r))).add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq3).const_mul (C / r))
    simpa using this


open Filter Topology in
theorem sol : ∃ k c : ℝ, IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k ∧
      IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / k ^ n) atTop (𝓝 c) := by
  have hb : ∀ t, ((a (t + 1) : ℚ) : ℝ) = ((N (t + 1) : ℤ) : ℝ) / 20 := by
    intro t; unfold a; push_cast; rfl
  have b0 : ((a (0 + 1) : ℚ) : ℝ) = 5 := by rw [hb, N1]; norm_num
  have b1 : ((a (1 + 1) : ℚ) : ℝ) = 17 := by rw [hb, N2]; norm_num
  have b2 : ((a (2 + 1) : ℚ) : ℝ) = 54 := by rw [hb, N3]; norm_num
  have br : ∀ t, ((a (t + 3 + 1) : ℚ) : ℝ) = 3 * ((a (t + 2 + 1) : ℚ) : ℝ) + ((a (t + 1 + 1) : ℚ) : ℝ) -
      ((a (t + 1) : ℚ) : ℝ) := by
    intro t
    rw [hb, hb, hb, hb, show t + 3 + 1 = t + 4 by omega, show t + 2 + 1 = t + 3 by omega,
      show t + 1 + 1 = t + 2 by omega]
    have h := recN t
    have h' : ((N (t + 4) : ℤ) : ℝ) = ((3 * N (t + 3) + N (t + 2) - N (t + 1) : ℤ) : ℝ) := by rw [h]
    push_cast at h' ⊢
    rw [h']; ring
  obtain ⟨k, c, hk, hc, hlim⟩ := asym (fun t => ((a (t + 1) : ℚ) : ℝ)) b0 b1 b2 br
  refine ⟨k, c, hk, hc, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact hlim

end OMA.Helpers_a183712

open OMA.Helpers_a183712 in
theorem OMA.reusedTarget_oeis_a183712_R1 : type_of% @OMA.S_oeis_a183712.main := sol

theorem OMA.solution : OMA.R_oeis_a183712_R1.H1 := by
  have T := OMA.reusedTarget_oeis_a183712_R1
  exact ⟨T.choose, T.choose_spec.choose_spec.1⟩
