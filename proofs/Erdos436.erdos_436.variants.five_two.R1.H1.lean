import OMAReductions.R_Erdos436_erdos_436_variants_five_two_R1
import Mathlib

-- Adapted from @b-ionut-r's proof. The witness table uses a smaller cover.

namespace OMA436

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

def M : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

def decode (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => (a + d) :: decode (a + d) ds

def G : List (List ℕ) := ([[1], [], [5, 4, 15, 56], [6, 8, 6, 7, 8, 13, 1, 76, 99, 2176, 1974], [10, 1, 10, 11, 12, 10, 1, 43, 1, 21, 55, 67, 142, 56, 99, 2485], [12, 1, 12, 1, 13, 26, 12, 13, 14, 39, 25, 27, 129, 26, 1, 12, 261, 51, 53, 272, 715, 364, 2145, 2431], [17, 17, 16, 1, 33, 35, 16, 18, 16, 51, 52, 16, 86, 67, 119, 34, 120, 118, 103, 220, 69, 50, 426, 357, 373, 69, 101, 2313, 918], [18, 1, 19, 18, 19, 1, 19, 37, 20, 18, 19, 19, 1, 76, 38, 19, 18, 39, 56, 20, 19, 474, 247, 115, 114, 76, 19, 189, 647, 56, 494, 210, 114, 950, 1576, 153, 56, 190, 685], [22, 1, 22, 23, 1, 22, 23, 47, 46, 23, 45, 24, 23, 68, 1, 68, 24, 23, 22, 47, 160, 24, 115, 22, 208, 92, 91, 208, 367, 161, 1, 160, 115, 346, 91, 323, 321, 139, 1173, 68, 322, 2783], [28, 1, 28, 58, 1, 28, 30, 29, 28, 29, 29, 30, 58, 28, 88, 57, 1, 57, 29, 88, 57, 1, 57, 174, 261, 174, 146, 29, 58, 318, 1, 174, 29, 57, 203, 175, 115, 29, 465, 202, 59, 1131, 144, 116, 203, 784, 28, 754, 436, 319, 464], [31, 31, 62, 30, 93, 32, 61, 1, 123, 31, 32, 61, 62, 63, 92, 31, 31, 32, 31, 93, 30, 156, 155, 61, 93, 1, 248, 92, 156, 217, 1643, 310, 806, 651, 154, 279, 62, 155, 32, 403, 929], [36, 1, 73, 1, 74, 222, 222, 36, 1, 258, 75, 36, 333, 75, 221, 1, 36, 223, 370, 258, 297, 370, 36, 518, 1517, 1702, 112], [40, 246, 164, 42, 40, 83, 81, 83, 245, 123, 205, 165, 287, 737, 83, 40, 206, 819, 370, 2009, 204, 903, 574], [129, 171, 258, 86, 172, 129, 302, 85, 43, 1, 171, 559, 259, 902, 1506, 2795], [47, 47, 46, 48, 187, 1, 1927, 1504, 1645, 1127], [105, 159, 425, 2119, 636], [118, 295, 59, 412, 768, 235], [243, 61, 305, 794, 976, 1220], [133, 269, 268, 66, 671, 1608], [141, 426, 639, 1989, 354], [145, 1679, 512, 1533], [237, 236, 395], [83, 331, 249, 3736], [712, 1423, 1158, 4182], [387, 582, 582, 680, 2327, 2522], [100, 101, 102, 100, 506]]).map (decode 0)

def fac : ℕ → ℕ → List ℕ → List ℕ
  | k + 1, n, p :: ps => if n < p * p then (if n < 2 then [] else [n]) else
      if n % p = 0 then p :: fac k (n / p) (p :: ps) else fac k n ps
  | _, _, _ => []

def sv (vs : List (ZMod 5)) (l : List ℕ) : ZMod 5 := (l.map fun p => vs.getD (P.idxOf p) 0).sum

def ok (vs : List (ZMod 5)) (g : List ℕ) : Bool :=
  g.any fun n => sv vs (fac 40 n P) == 0 && sv vs (fac 40 (n + 1) P) == 0

set_option maxRecDepth 100000 in
lemma check : ∀ m ∈ M, ∀ n ∈ G.getD m [], 1 ≤ n ∧ n ≤ 7888 ∧ (fac 40 n P).prod = n ∧
    (fac 40 (n + 1) P).prod = n + 1 ∧ ∀ p ∈ fac 40 n P ++ fac 40 (n + 1) P,
      p.Prime ∧ p ∈ P ∧ P.idxOf p ≤ m := by
  decide +kernel

lemma sv_eq (w : ℕ → ZMod 5) (m : ℕ) (l : List ℕ) (h : ∀ p ∈ l, p ∈ P ∧ P.idxOf p ≤ m) :
    sv ((P.map w).take (m + 1)) l = (l.map w).sum := by
  unfold sv
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨h1, h2⟩ := h p hp
  simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le h2,
    List.idxOf_lt_length_iff.2 h1, List.getElem_idxOf]

end OMA436

open OMA436 in
set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos436_erdos_436_variants_five_two_R1.H1 := by
  intro w
  by_cases h : w 2 = 0
  · exact ⟨1, by decide, by simp [h]⟩
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  suffices H : ∀ v : ℕ → ZMod 5, v 2 = 1 → ∃ n ∈ Finset.Icc 1 7888,
      (n.primeFactorsList.map v).sum = 0 ∧ ((n+1).primeFactorsList.map v).sum = 0 by
    obtain ⟨n, hn, h1, h2⟩ := H (fun p => (w 2)⁻¹ * w p) (inv_mul_cancel₀ h)
    exact ⟨n, hn, by simpa [List.sum_map_mul_left, h] using h1,
      by simpa [List.sum_map_mul_left, h] using h2⟩
  intro w hw
  suffices h : ∃ m ∈ M, ok ((P.map w).take (m + 1)) (G.getD m []) by
    obtain ⟨m, hm, h⟩ := h
    obtain ⟨n, hn, h⟩ := List.any_eq_true.1 h
    obtain ⟨h0, hN, h1, h2, h3⟩ := check m hm n hn
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨n, Finset.mem_Icc.2 ⟨h0, hN⟩, ?_, ?_⟩
    · rw [← ((Nat.primeFactorsList_unique h1 fun p hp => (h3 p (by simp [hp])).1).map w).sum_eq,
        ← sv_eq w m _ fun p hp => (h3 p (by simp [hp])).2]
      exact h.1
    · rw [← ((Nat.primeFactorsList_unique h2 fun p hp => (h3 p (by simp [hp])).1).map w).sum_eq,
        ← sv_eq w m _ fun p hp => (h3 p (by simp [hp])).2]
      exact h.2
  simp only [M, P, hw, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left,
    List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero]
  generalize w 3 = v1, w 5 = v2, w 7 = v3, w 11 = v4, w 13 = v5, w 17 = v6, w 19 = v7, w 23 = v8, w 29 = v9, w 31 = v10, w 37 = v11, w 41 = v12, w 43 = v13, w 47 = v14, w 53 = v15, w 59 = v16, w 61 = v17, w 67 = v18, w 71 = v19, w 73 = v20, w 79 = v21, w 83 = v22, w 89 = v23, w 97 = v24, w 101 = v25
  revert v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25
  simp only [forall_or_left]
  refine Or.inr fun v1 => ?_
  fin_cases v1 <;> refine Or.inr fun v2 => ?_
  all_goals fin_cases v2 <;> decide +kernel
