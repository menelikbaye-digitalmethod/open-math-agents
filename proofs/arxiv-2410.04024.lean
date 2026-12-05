import OMAStatements.S_arxiv_2410_04024
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace PaleyCounter
open OMA.S_arxiv_2410_04024
instance : Fact (Nat.Prime 31) := ⟨by decide⟩
instance : Fact (∀ r : ZMod 31, r ^ 2 ≠ (-1 : ZMod 31) + 0 * r) :=
  ⟨by decide +kernel⟩
abbrev F := QuadraticAlgebra (ZMod 31) (-1) 0
instance : Fintype F :=
  Fintype.ofEquiv (ZMod 31 × ZMod 31) (QuadraticAlgebra.equivProd (-1) 0).symm
def vertex : Fin 17 → F := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩, ⟨10, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨24, 0⟩, ⟨28, 0⟩, ⟨29, 0⟩, ⟨30, 0⟩, ⟨0, 1⟩, ⟨0, 30⟩]
def C : Finset F := Finset.univ.image vertex
def root (i j : Fin 17) : F :=
  let k : ℕ := ![![0, 930, 713, 20, 651, 868, 527, 27, 837, 17, 28, 21, 620, 23, 30, 151, 864],
    ![30, 0, 930, 713, 26, 496, 868, 558, 27, 589, 17, 16, 29, 620, 23, 701, 298],
    ![23, 30, 0, 930, 775, 651, 496, 24, 558, 682, 589, 28, 25, 29, 620, 277, 742],
    ![620, 23, 30, 0, 899, 26, 651, 22, 24, 744, 682, 17, 806, 25, 29, 327, 668],
    ![21, 806, 25, 29, 0, 713, 20, 496, 868, 558, 27, 18, 17, 28, 16, 946, 47],
    ![28, 16, 21, 806, 23, 0, 930, 26, 651, 22, 24, 27, 682, 589, 17, 204, 793],
    ![17, 28, 16, 21, 620, 30, 0, 775, 26, 19, 22, 558, 744, 682, 589, 764, 237],
    ![837, 18, 744, 682, 16, 806, 25, 0, 930, 26, 651, 868, 24, 558, 27, 834, 183],
    ![27, 837, 18, 744, 28, 21, 806, 30, 0, 775, 26, 496, 22, 24, 558, 894, 119],
    ![527, 19, 22, 24, 18, 682, 589, 806, 25, 0, 930, 20, 651, 496, 868, 644, 365],
    ![868, 527, 19, 22, 837, 744, 682, 21, 806, 30, 0, 713, 26, 651, 496, 428, 583],
    ![651, 496, 868, 527, 558, 837, 18, 28, 16, 620, 23, 0, 899, 775, 26, 526, 495],
    ![20, 899, 775, 26, 527, 22, 24, 744, 682, 21, 806, 29, 0, 930, 713, 455, 548],
    ![713, 20, 899, 775, 868, 19, 22, 18, 744, 16, 21, 25, 30, 0, 930, 85, 922],
    ![930, 713, 20, 899, 496, 527, 19, 837, 18, 28, 16, 806, 23, 30, 0, 611, 394],
    ![864, 394, 922, 548, 495, 583, 365, 119, 183, 237, 793, 47, 668, 742, 298, 0, 960],
    ![151, 611, 85, 455, 526, 428, 644, 894, 834, 764, 204, 946, 327, 277, 701, 61, 0]] i j
  ⟨(k % 31 : ℕ), (k / 31 : ℕ)⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_0 : ∀ j, vertex 0 - vertex j = root 0 j * root 0 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_1 : ∀ j, vertex 1 - vertex j = root 1 j * root 1 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_2 : ∀ j, vertex 2 - vertex j = root 2 j * root 2 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_3 : ∀ j, vertex 3 - vertex j = root 3 j * root 3 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_4 : ∀ j, vertex 4 - vertex j = root 4 j * root 4 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_5 : ∀ j, vertex 5 - vertex j = root 5 j * root 5 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_6 : ∀ j, vertex 6 - vertex j = root 6 j * root 6 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_7 : ∀ j, vertex 7 - vertex j = root 7 j * root 7 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_8 : ∀ j, vertex 8 - vertex j = root 8 j * root 8 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_9 : ∀ j, vertex 9 - vertex j = root 9 j * root 9 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_10 : ∀ j, vertex 10 - vertex j = root 10 j * root 10 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_11 : ∀ j, vertex 11 - vertex j = root 11 j * root 11 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_12 : ∀ j, vertex 12 - vertex j = root 12 j * root 12 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_13 : ∀ j, vertex 13 - vertex j = root 13 j * root 13 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_14 : ∀ j, vertex 14 - vertex j = root 14 j * root 14 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_15 : ∀ j, vertex 15 - vertex j = root 15 j * root 15 j := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma root_row_16 : ∀ j, vertex 16 - vertex j = root 16 j * root 16 j := by
  decide +kernel
lemma root_spec (i j : Fin 17) : vertex i - vertex j = root i j * root i j := by
  fin_cases i
  · exact root_row_0 j
  · exact root_row_1 j
  · exact root_row_2 j
  · exact root_row_3 j
  · exact root_row_4 j
  · exact root_row_5 j
  · exact root_row_6 j
  · exact root_row_7 j
  · exact root_row_8 j
  · exact root_row_9 j
  · exact root_row_10 j
  · exact root_row_11 j
  · exact root_row_12 j
  · exact root_row_13 j
  · exact root_row_14 j
  · exact root_row_15 j
  · exact root_row_16 j
lemma vertex_injective : Function.Injective vertex := by decide +kernel
lemma C_card : C.card = 17 := by
  rw [C, Finset.card_image_of_injective _ vertex_injective]
  decide
lemma F_card : Fintype.card F = 31 ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 31) 0)]
  norm_num
lemma C_clique : (paley F).IsClique (C : Set F) := by
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨hxy, Or.inl ⟨root i j, root_spec i j⟩⟩

def blocker (a b : ZMod 31) : Fin 17 :=
  ![![0, 0, 3, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 3, 0],
    ![0, 4, 5, 3, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, 0, 3, 5, 4],
    ![0, 4, 4, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 4, 4],
    ![0, 4, 0, 1, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1, 0, 4],
    ![15, 0, 1, 2, 3, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 3, 2, 1, 0],
    ![15, 0, 0, 0, 7, 2, 0, 0, 0, 0, 1, 0, 2, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 0, 0, 2, 7, 0, 0, 0],
    ![15, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 3, 2, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 5, 3, 1, 0, 0, 1, 3, 5, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1],
    ![15, 0, 0, 0, 1, 0, 1, 2, 3, 0, 2, 0, 0, 4, 0, 1, 1, 0, 4, 0, 0, 2, 0, 3, 2, 1, 0, 1, 0, 0, 0],
    ![0, 1, 0, 1, 2, 0, 0, 0, 0, 1, 0, 1, 1, 6, 0, 0, 0, 0, 6, 1, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0, 1],
    ![0, 2, 0, 2, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 0, 1, 0, 2, 0, 2],
    ![15, 0, 1, 0, 0, 0, 1, 0, 0, 1, 2, 3, 0, 0, 1, 1, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 1, 0],
    ![15, 0, 0, 0, 1, 1, 2, 1, 0, 2, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 0, 2, 0, 1, 2, 1, 1, 0, 0, 0],
    ![15, 0, 1, 0, 0, 2, 3, 2, 1, 3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 3, 1, 2, 3, 2, 0, 0, 1, 0],
    ![15, 0, 2, 1, 0, 3, 0, 3, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 3, 0, 3, 0, 1, 2, 0],
    ![0, 1, 0, 0, 0, 4, 0, 0, 1, 0, 0, 2, 1, 0, 2, 2, 2, 2, 0, 1, 2, 0, 0, 1, 0, 0, 4, 0, 0, 0, 1],
    ![0, 2, 0, 0, 0, 4, 0, 0, 2, 0, 0, 3, 2, 0, 3, 3, 3, 3, 0, 2, 3, 0, 0, 2, 0, 0, 4, 0, 0, 0, 2],
    ![15, 0, 1, 1, 0, 5, 0, 1, 0, 0, 0, 5, 0, 0, 4, 4, 4, 4, 0, 0, 5, 0, 0, 0, 1, 0, 5, 0, 1, 1, 0],
    ![15, 0, 2, 0, 0, 4, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 4, 0, 0, 2, 0],
    ![15, 0, 0, 0, 1, 6, 2, 3, 0, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 2, 0, 3, 2, 6, 1, 0, 0, 0],
    ![15, 0, 1, 0, 0, 0, 3, 0, 0, 3, 1, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 1, 3, 0, 0, 3, 0, 0, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 1, 0, 1, 0, 1, 0, 1],
    ![0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 0, 0, 0, 1, 2, 0, 2],
    ![15, 0, 0, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 2, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 1, 3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1],
    ![15, 0, 1, 1, 0, 0, 1, 0, 3, 0, 0, 1, 2, 5, 0, 0, 0, 0, 5, 2, 1, 0, 0, 3, 0, 1, 0, 0, 1, 1, 0],
    ![15, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 3, 4, 1, 1, 1, 1, 4, 3, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![15, 0, 1, 1, 2, 2, 0, 0, 1, 1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0],
    ![0, 1, 0, 2, 3, 0, 1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 1, 0, 3, 2, 0, 1],
    ![0, 2, 1, 0, 5, 0, 2, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 2, 0, 5, 0, 1, 2],
    ![0, 3, 2, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 2, 3]] a b
def baseSquares : Finset (ZMod 31) := {0, 1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28}
lemma base_square_mem : ∀ a : ZMod 31, a * a ∈ baseSquares := by
  decide +kernel
lemma not_square_of_not_mem {a : ZMod 31} (ha : a ∉ baseSquares) : ¬ IsSquare a := by
  rintro ⟨r,hr⟩
  apply ha
  rw [hr]
  exact base_square_mem r
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_0 : ∀ b : ZMod 31,
    (⟨0,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨0,b⟩ : F) - vertex (blocker 0 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_1 : ∀ b : ZMod 31,
    (⟨1,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨1,b⟩ : F) - vertex (blocker 1 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_2 : ∀ b : ZMod 31,
    (⟨2,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨2,b⟩ : F) - vertex (blocker 2 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_3 : ∀ b : ZMod 31,
    (⟨3,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨3,b⟩ : F) - vertex (blocker 3 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_4 : ∀ b : ZMod 31,
    (⟨4,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨4,b⟩ : F) - vertex (blocker 4 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_5 : ∀ b : ZMod 31,
    (⟨5,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨5,b⟩ : F) - vertex (blocker 5 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_6 : ∀ b : ZMod 31,
    (⟨6,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨6,b⟩ : F) - vertex (blocker 6 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_7 : ∀ b : ZMod 31,
    (⟨7,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨7,b⟩ : F) - vertex (blocker 7 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_8 : ∀ b : ZMod 31,
    (⟨8,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨8,b⟩ : F) - vertex (blocker 8 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_9 : ∀ b : ZMod 31,
    (⟨9,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨9,b⟩ : F) - vertex (blocker 9 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_10 : ∀ b : ZMod 31,
    (⟨10,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨10,b⟩ : F) - vertex (blocker 10 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_11 : ∀ b : ZMod 31,
    (⟨11,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨11,b⟩ : F) - vertex (blocker 11 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_12 : ∀ b : ZMod 31,
    (⟨12,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨12,b⟩ : F) - vertex (blocker 12 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_13 : ∀ b : ZMod 31,
    (⟨13,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨13,b⟩ : F) - vertex (blocker 13 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_14 : ∀ b : ZMod 31,
    (⟨14,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨14,b⟩ : F) - vertex (blocker 14 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_15 : ∀ b : ZMod 31,
    (⟨15,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨15,b⟩ : F) - vertex (blocker 15 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_16 : ∀ b : ZMod 31,
    (⟨16,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨16,b⟩ : F) - vertex (blocker 16 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_17 : ∀ b : ZMod 31,
    (⟨17,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨17,b⟩ : F) - vertex (blocker 17 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_18 : ∀ b : ZMod 31,
    (⟨18,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨18,b⟩ : F) - vertex (blocker 18 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_19 : ∀ b : ZMod 31,
    (⟨19,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨19,b⟩ : F) - vertex (blocker 19 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_20 : ∀ b : ZMod 31,
    (⟨20,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨20,b⟩ : F) - vertex (blocker 20 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_21 : ∀ b : ZMod 31,
    (⟨21,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨21,b⟩ : F) - vertex (blocker 21 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_22 : ∀ b : ZMod 31,
    (⟨22,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨22,b⟩ : F) - vertex (blocker 22 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_23 : ∀ b : ZMod 31,
    (⟨23,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨23,b⟩ : F) - vertex (blocker 23 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_24 : ∀ b : ZMod 31,
    (⟨24,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨24,b⟩ : F) - vertex (blocker 24 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_25 : ∀ b : ZMod 31,
    (⟨25,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨25,b⟩ : F) - vertex (blocker 25 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_26 : ∀ b : ZMod 31,
    (⟨26,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨26,b⟩ : F) - vertex (blocker 26 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_27 : ∀ b : ZMod 31,
    (⟨27,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨27,b⟩ : F) - vertex (blocker 27 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_28 : ∀ b : ZMod 31,
    (⟨28,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨28,b⟩ : F) - vertex (blocker 28 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_29 : ∀ b : ZMod 31,
    (⟨29,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨29,b⟩ : F) - vertex (blocker 29 b)) ∉ baseSquares := by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma exclusion_row_30 : ∀ b : ZMod 31,
    (⟨30,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨30,b⟩ : F) - vertex (blocker 30 b)) ∉ baseSquares := by
  decide +kernel
lemma exclusion (a b : ZMod 31) :
    (⟨a,b⟩ : F) ∈ C ∨
      ¬ IsSquare (QuadraticAlgebra.norm ((⟨a,b⟩ : F) - vertex (blocker a b))) := by
  have hb : (⟨a,b⟩ : F) ∈ C ∨
      QuadraticAlgebra.norm ((⟨a,b⟩ : F) - vertex (blocker a b)) ∉ baseSquares := by
    fin_cases a
    · exact exclusion_row_0 b
    · exact exclusion_row_1 b
    · exact exclusion_row_2 b
    · exact exclusion_row_3 b
    · exact exclusion_row_4 b
    · exact exclusion_row_5 b
    · exact exclusion_row_6 b
    · exact exclusion_row_7 b
    · exact exclusion_row_8 b
    · exact exclusion_row_9 b
    · exact exclusion_row_10 b
    · exact exclusion_row_11 b
    · exact exclusion_row_12 b
    · exact exclusion_row_13 b
    · exact exclusion_row_14 b
    · exact exclusion_row_15 b
    · exact exclusion_row_16 b
    · exact exclusion_row_17 b
    · exact exclusion_row_18 b
    · exact exclusion_row_19 b
    · exact exclusion_row_20 b
    · exact exclusion_row_21 b
    · exact exclusion_row_22 b
    · exact exclusion_row_23 b
    · exact exclusion_row_24 b
    · exact exclusion_row_25 b
    · exact exclusion_row_26 b
    · exact exclusion_row_27 b
    · exact exclusion_row_28 b
    · exact exclusion_row_29 b
    · exact exclusion_row_30 b
  exact hb.imp id not_square_of_not_mem
def scalarRoot (a : ZMod 31) : F :=
  let k : ℕ := ![0, 30, 23, 620, 29, 25, 806, 21, 16, 28, 17, 589, 682, 744, 18, 837, 27, 558, 24, 22, 19, 527, 868, 496, 651, 26, 775, 899, 20, 713, 930] a
  ⟨(k % 31 : ℕ), (k / 31 : ℕ)⟩
lemma scalarRoot_spec : ∀ a : ZMod 31, (⟨a,0⟩ : F) = scalarRoot a * scalarRoot a := by
  decide +kernel
lemma scalar_square (a : ZMod 31) : IsSquare (⟨a,0⟩ : F) :=
  ⟨scalarRoot a, scalarRoot_spec a⟩
lemma square_norm {z : F} (h : IsSquare z) : IsSquare (QuadraticAlgebra.norm z) :=
  IsSquare.map (QuadraticAlgebra.norm : F →* ZMod 31) h
lemma norm_reverse (x y : F) :
    QuadraticAlgebra.norm (y-x) = QuadraticAlgebra.norm (x-y) := by
  simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub]
  ring
lemma nonadj (x y : F) (h : ¬ IsSquare (QuadraticAlgebra.norm (x-y))) :
    ¬ (paley F).Adj x y := by
  rintro ⟨_, hxy | hyx⟩
  · exact h (square_norm hxy)
  · exact h (by simpa only [norm_reverse] using square_norm hyx)
lemma C_maximal : IsMaxlClique (paley F) C := by
  refine ⟨C_clique, ?_⟩
  intro D hD hCD
  apply Finset.Subset.antisymm hCD
  intro z hzD
  by_contra hzC
  obtain ⟨a,b⟩ := z
  have hc := (exclusion a b).resolve_left hzC
  have hv : vertex (blocker a b) ∈ C := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hne : (⟨a,b⟩ : F) ≠ vertex (blocker a b) := by
    intro heq
    exact hzC (heq.symm ▸ hv)
  exact nonadj _ _ hc (hD hzD (hCD hv) hne)
def line : Finset F := Finset.univ.image (fun a : ZMod 31 => (⟨a,0⟩ : F))
lemma line_card : line.card = 31 := by
  rw [line, Finset.card_image_of_injective _]
  · simp
  · intro a b h
    exact congrArg QuadraticAlgebra.re h
lemma line_clique : (paley F).IsClique (line : Set F) := by
  intro x hx y hy hxy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨hxy, Or.inl ?_⟩
  convert scalar_square (a-b) using 1 <;> congr 1
lemma second_lower : 17 ≤ secondMaxlSize (paley F) := by
  classical
  obtain ⟨D,hD⟩ := (paley F).maximumClique_exists
  have hbig : 31 ≤ D.card := by simpa only [line_card] using hD.maximum line line_clique
  have hmax : IsMaxlClique (paley F) D := by
    refine ⟨hD.isClique, ?_⟩
    intro E hE hDE
    exact Finset.eq_of_subset_of_card_le hDE (hD.maximum E hE)
  apply le_csSup
  · refine ⟨Fintype.card F, ?_⟩
    rintro s ⟨E,_,rfl,_⟩
    exact Finset.card_le_univ E
  · exact ⟨C,C_maximal,C_card,D,hmax,by omega⟩
end PaleyCounter
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04024.main) := by
  intro h
  have hs := (h 31 PaleyCounter.F PaleyCounter.F_card (by decide) (by decide)).1
  have hle := PaleyCounter.second_lower
  norm_num [OMA.S_arxiv_2410_04024.conjSize] at hs
  omega
