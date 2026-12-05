import OMAStatements.S_mo_471586
import Mathlib

namespace P471586

def PRep (m : ℕ) : Prop :=
  ∃ K : Finset ℕ, (∀ k ∈ K, (k + 1) * (k + 2) ≤ 2 * m) ∧ 2 * m = ∑ k ∈ K, (k + 1) * (k + 2)

def findRep : ℕ → ℕ → Option (List ℕ)
  | 0, _ => some []
  | t, 0 => if t = 2 then some [0] else none
  | t, k + 1 =>
    let p := (k + 2) * (k + 3)
    if p ≤ t then
      match findRep (t - p) k with
      | some L => some ((k + 1) :: L)
      | none => findRep t k
    else findRep t k

lemma rep_all : ∀ m, 34 ≤ m → PRep m := by
  have hbase : ∀ m ∈ Finset.Icc 34 78,
      let K := ((findRep (2 * m) 11).getD []).toFinset
      (∀ k ∈ K, (k + 1) * (k + 2) ≤ 2 * m) ∧ 2 * m = ∑ k ∈ K, (k + 1) * (k + 2) := by
    decide +kernel
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hb : m ≤ 78
    · exact ⟨_, (hbase m (Finset.mem_Icc.mpr ⟨hm, hb⟩)).1,
        (hbase m (Finset.mem_Icc.mpr ⟨hm, hb⟩)).2⟩
    have hex : ∃ k, 2 * (m - 34) < (k + 2) * (k + 3) := ⟨m, by
      have : 2 * (m - 34) ≤ 2 * m := by omega
      nlinarith⟩
    set k := Nat.find hex
    have hk1 : 2 * (m - 34) < (k + 2) * (k + 3) := Nat.find_spec hex
    have hk8 : 8 ≤ k := by
      by_contra! h
      have : (k + 2) * (k + 3) ≤ 9 * 10 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hk2 : (k + 1) * (k + 2) ≤ 2 * (m - 34) := by
      simpa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 3 = k + 2 by omega] using
        Nat.find_min hex (show k - 1 < k by omega)
    let t := (k + 1) * (k + 2) / 2
    have ht : (k + 1) * (k + 2) = 2 * t :=
      (Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k + 1))).symm
    have h9 : 9 * (k + 2) ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_right _ (by omega)
    have he3 : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
    obtain ⟨K, hK1, hK2⟩ := ih (m - t) (by omega) (by omega)
    have hkK : k ∉ K := fun hkm => by have := hK1 k hkm; omega
    refine ⟨insert k K, fun i hi => ?_, by rw [Finset.sum_insert hkK, ← hK2]; omega⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    · have := hK1 i hi; omega

def Fsum (c : ℕ) : ℕ := ∑ k ∈ Finset.range (c + 1), (k + 2)

lemma Fsum_two (c : ℕ) : 2 * Fsum c = (c + 1) * (c + 4) := by
  induction c with
  | zero => rfl
  | succ c ih => unfold Fsum at ih ⊢; rw [Finset.sum_range_succ, mul_add, ih]; ring

end P471586

open P471586 in
theorem OMA.solution : type_of% @OMA.S_mo_471586.main := by
  refine ⟨300, fun a ha => ?_⟩
  have hex : ∃ c, a < Fsum (c + 1) + 68 := ⟨a, by have := Fsum_two (a + 1); nlinarith⟩
  set c := Nat.find hex with hc
  have hc1 : a < Fsum (c + 1) + 68 := Nat.find_spec hex
  have hc10 : 10 ≤ c := by
    by_contra! h
    have h2 := Fsum_two (c + 1)
    have h3 : (c + 1 + 1) * (c + 1 + 4) ≤ 11 * 14 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc0 : Fsum c + 68 ≤ a := by
    simpa [show c - 1 + 1 = c by omega] using Nat.find_min hex (show c - 1 < c by omega)
  have fs (n : ℕ) : Fsum (n + 1) = Fsum n + (n + 3) := Finset.sum_range_succ _ _
  have f1 := fs (c - 1); have f2 := fs (c - 2); have f0 := fs c
  rw [show c - 1 + 1 = c by omega] at f1
  rw [show c - 2 + 1 = c - 1 by omega] at f2
  obtain ⟨c', hc'1, hc'2, hc'3, hc'4, hc'5⟩ : ∃ c', c ≤ c' + 2 ∧ c' ≤ c ∧ Fsum c' + 68 ≤ a ∧
      a - Fsum c' < 3 * c + 74 ∧ (a - Fsum c') % 2 = 0 := by
    by_cases p0 : (a - Fsum c) % 2 = 0
    · exact ⟨c, by omega, le_rfl, hc0, by omega, p0⟩
    by_cases p1 : (a - Fsum (c - 1)) % 2 = 0
    · exact ⟨c - 1, by omega, by omega, by omega, by omega, p1⟩
    · exact ⟨c - 2, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨K, hK1, hK2⟩ := rep_all ((a - Fsum c') / 2) (by omega)
  have hKsub : K ⊆ Finset.range (c' + 1) := fun k hk => Finset.mem_range.mpr <| by
    by_contra! hcon
    have := hK1 k hk
    have : c * (c + 1) ≤ (c' + 2) * (c' + 3) := Nat.mul_le_mul (by omega) (by omega)
    have : 10 * (c + 1) ≤ c * (c + 1) := Nat.mul_le_mul_right _ hc10
    have : (c' + 2) * (c' + 3) ≤ (k + 1) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨c', fun k => if k ∈ K then 2 else 1, fun k _ => by dsimp only; split_ifs <;> decide, ?_⟩
  have hterm (k : ℕ) : (k + 2) ^ (if k ∈ K then 2 else 1) =
      (k + 2) + if k ∈ K then (k + 1) * (k + 2) else 0 := by split_ifs <;> ring
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hKsub]
  change a = Fsum c' + _
  omega
