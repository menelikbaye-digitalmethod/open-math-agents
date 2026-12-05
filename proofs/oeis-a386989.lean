import OMAStatements.S_oeis_a386989
import Mathlib

open OMA.S_oeis_a386989

theorem denseBlocks_nonempty (l : List ℕ) (h : l ≠ []) : denseBlocks l ≠ [] := by
  induction l using denseBlocks.induct with
  | case1 => contradiction
  | case2 x => simp [denseBlocks]
  | case3 x y rest hxy ih =>
    simp only [denseBlocks, if_pos hxy]
    cases hb : denseBlocks (y :: rest) with
    | nil => exact False.elim (ih (by simp) hb)
    | cons z zs => simp [List.modifyHead]
  | case4 x y rest hxy ih => simp [denseBlocks, hxy]

theorem denseBlocks_length (l : List ℕ) (h : l ≠ []) :
    (denseBlocks l).length = 1 + (l.zip l.tail).countP (fun (x,y) => decide (2*x < y)) := by
  induction l using denseBlocks.induct with
  | case1 => contradiction
  | case2 x => simp [denseBlocks]
  | case3 x y rest hxy ih =>
    have hl := ih (by simp)
    have hn := denseBlocks_nonempty (y :: rest) (by simp)
    cases hb : denseBlocks (y :: rest) with
    | nil => contradiction
    | cons z zs => simp_all [denseBlocks, List.modifyHead]
  | case4 x y rest hxy ih =>
    have hl := ih (by simp)
    simp only [denseBlocks, if_neg hxy, List.length_cons, List.tail_cons, List.zip_cons_cons, List.countP_cons]
    have hlt : 2 * x < y := by omega
    simp_all <;> omega

theorem gap_odd {n x y : ℕ} (hy : y ∣ n) (hmid : ∀ z, z ∣ n → x < z → z < y → False) :
    (2*x < y) ↔ Odd y ∧ 2*x ≤ y := by
  constructor
  · intro hgap
    constructor
    · by_contra h
      have he : Even y := Nat.not_odd_iff_even.mp h
      rcases he with ⟨z, hz⟩
      have hzdiv : z ∣ n := dvd_trans (dvd_mul_right z 2) (by simpa [hz, Nat.mul_two] using hy)
      apply hmid z hzdiv <;> omega
    · omega
  · rintro ⟨ho, hle⟩
    rcases ho with ⟨z, hz⟩
    omega

theorem count_gap (n : ℕ) (l : List ℕ) (lo : ℕ)
    (hs : l.Pairwise (· < ·))
    (hd : ∀ z ∈ l, z ∣ n)
    (hlo : ∀ z ∈ l, lo ≤ z)
    (hc : ∀ z, z ∣ n → lo ≤ z → z ∈ l) :
    (l.zip l.tail).countP (fun (x,y) => decide (2*x < y)) =
    (l.zip l.tail).countP (fun (x,y) => decide (Odd y ∧ 2*x ≤ y)) := by
  induction l using List.twoStepInduction generalizing lo with
  | nil => simp
  | singleton x => simp
  | cons_cons x y rest ihx ihy =>
    have hs1 := List.pairwise_cons.mp hs
    have hxy : x < y := hs1.1 y (by simp)
    have hs2 := List.pairwise_cons.mp hs1.2
    have hy : y ∣ n := hd y (by simp)
    have hmid : ∀ z, z ∣ n → x < z → z < y → False := by
      intro z hz hxz hzy
      have hmem := hc z hz (by have := hlo x (by simp); omega)
      simp only [List.mem_cons] at hmem
      rcases hmem with hzx | hzy' | hrest
      · omega
      · omega
      · have := hs2.1 z hrest; omega
    have heq := gap_odd hy hmid
    have htail : ∀ z, z ∣ n → y ≤ z → z ∈ y :: rest := by
      intro z hz hyz
      have hmem := hc z hz (by have := hlo x (by simp); omega)
      simp only [List.mem_cons] at hmem
      rcases hmem with hzx | hmem
      · omega
      · exact List.mem_cons.mpr hmem
    have hrec := ihy y y hs1.2 (by intro z hz; exact hd z (by simp [hz]))
      (by intro z hz; rcases List.mem_cons.mp hz with rfl | hz; omega; exact Nat.le_of_lt (hs2.1 z hz)) htail
    simp only [List.tail_cons] at hrec
    simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons]
    simp only [heq, hrec]
theorem OMA.solution : type_of% @OMA.S_oeis_a386989.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hmem : ∀ z : ℕ, z ∈ sortedDivisors n ↔ z ∣ n := by
    intro z
    simp [sortedDivisors, Nat.mem_divisors, hn0]
  have hne : sortedDivisors n ≠ [] := by
    intro h
    have h1 : 1 ∈ sortedDivisors n := (hmem 1).2 (one_dvd n)
    simp [h] at h1
  have hs : (sortedDivisors n).Pairwise (· < ·) := by
    exact (Finset.sortedLT_sort n.divisors).pairwise
  have hg := count_gap n (sortedDivisors n) 0 hs
    (by intro z hz; exact (hmem z).1 hz)
    (by intro z hz; omega)
    (by intro z hz _; exact (hmem z).2 hz)
  have hb := denseBlocks_length (sortedDivisors n) hne
  rw [hg] at hb
  simpa [row, a237271, Bool.decide_and] using hb