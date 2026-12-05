import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1

/-!
A finite certificate, unrestricted quadratic representations, and a uniform
comparison of unrestricted and nonnegative representation counts.
-/

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R1

open OeisA160324

def H1 : Prop :=
  ∀ n : ℕ, n < 1000 → ∃ x y z : ℕ,
    x ^ 2 + OeisA160324.pentagonal y + hexagonal z = n

def H2 : Prop :=
  ∀ n : ℕ, ∃ u v w : ℕ,
    u % 2 = 1 ∧ u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * n + 4

def H3 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (∑ u ∈ Finset.range ((24 * n + 4).sqrt + 1),
      ∑ v ∈ Finset.range ((24 * n + 4).sqrt + 1),
        ∑ w ∈ Finset.range ((24 * n + 4).sqrt + 1),
          if u % 2 = 1 ∧ u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * n + 4
          then 1 else 0) ≤ 16 * a n

lemma square_le_polygonal (k x : ℕ) (hk : 4 ≤ k) :
    x ^ 2 ≤ polygonalNumber k x := by
  cases x with
  | zero => simp [polygonalNumber]
  | succ x =>
    have hd : 2 ∣ (x + 1) * x := by
      rcases (show 2 ∣ x ∨ 2 ∣ x + 1 by omega) with h | h
      · exact dvd_mul_of_dvd_right h _
      · exact dvd_mul_of_dvd_left h _
    have he := Nat.div_mul_cancel hd
    have hm := Nat.mul_le_mul_right ((x + 1) * x / 2)
      (show 2 ≤ k - 2 by omega)
    simp only [polygonalNumber, Nat.succ_sub_one]
    nlinarith only [he, hm]

lemma positive_of_representation (n x y z : ℕ)
    (he : x ^ 2 + OeisA160324.pentagonal y + hexagonal z = n) : 0 < a n := by
  have hy := square_le_polygonal 5 y (by omega)
  have hz := square_le_polygonal 6 z (by omega)
  change y ^ 2 ≤ OeisA160324.pentagonal y at hy
  change z ^ 2 ≤ hexagonal z at hz
  have hx' : x ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hy' : y ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hz' : z ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  simp only [a, Finset.sum_pos_iff]
  refine ⟨x, Finset.mem_range.mpr (by omega),
    y, Finset.mem_range.mpr (by omega),
    z, Finset.mem_range.mpr (by omega), ?_⟩
  simp [he]

theorem main : H1 → H2 → H3 → OMA.R_OeisA160324_conjecture2_R1_H1_R1.H1 := by
  intro finite_bound quadratic comparison n
  by_cases hn : n < 1000
  · obtain ⟨x, y, z, he⟩ := finite_bound n hn
    exact positive_of_representation n x y z he
  · obtain ⟨u, v, w, hu, he⟩ := quadratic n
    have hub : u ≤ (24 * n + 4).sqrt := Nat.le_sqrt'.mpr (by omega)
    have hvb : v ≤ (24 * n + 4).sqrt := Nat.le_sqrt'.mpr (by omega)
    have hwb : w ≤ (24 * n + 4).sqrt := Nat.le_sqrt'.mpr (by omega)
    have hp : 0 <
        (∑ u ∈ Finset.range ((24 * n + 4).sqrt + 1),
          ∑ v ∈ Finset.range ((24 * n + 4).sqrt + 1),
            ∑ w ∈ Finset.range ((24 * n + 4).sqrt + 1),
              if u % 2 = 1 ∧ u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * n + 4
              then 1 else 0) := by
      simp only [Finset.sum_pos_iff]
      refine ⟨u, Finset.mem_range.mpr (by omega),
        v, Finset.mem_range.mpr (by omega),
        w, Finset.mem_range.mpr (by omega), ?_⟩
      simp [hu, he]
    have hb := comparison n (by omega)
    have hpos : 0 < 16 * a n := lt_of_lt_of_le hp hb
    omega

end OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R1
