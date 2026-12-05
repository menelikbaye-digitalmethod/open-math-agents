import OMAStatements.S_mo_288894
import Mathlib

open OMA.S_mo_288894

private lemma sum_toFinset_le_map_sum (l : List ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hx]
      exact Nat.add_le_add_left ih _

theorem OMA.solution : type_of% @OMA.S_mo_288894.main := by
  intro rate hunb ⟨C, D, B, N, h⟩
  set k := C * D * B
  set L := 2 * k
  obtain ⟨n, hn, hlt⟩ := hunb (D * (B * (2 * 2 ^ L))) N
  obtain ⟨out, hbits, hrate, hlen⟩ := h n hn
  set P := primes out
  set M := P.card
  set S := P.filter (fun a => digits a ≤ L)
  set T := P.filter (fun a => ¬ digits a ≤ L)
  have hsumP : ∑ a ∈ P, digits a ≤ k * M := by
    calc ∑ a ∈ P, digits a
        ≤ ∑ a ∈ out.toFinset, digits a :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ bits out := sum_toFinset_le_map_sum out digits
      _ ≤ C * rate n := hbits
      _ ≤ C * (D * out.length) := Nat.mul_le_mul_left C hrate
      _ ≤ C * (D * (B * M)) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left D hlen)
      _ = k * M := by simp [k, mul_assoc]
  have hT : T.card * (L + 1) ≤ k * M := by
    calc T.card * (L + 1)
        = ∑ _a ∈ T, (L + 1) := by simp
      _ ≤ ∑ a ∈ T, digits a := Finset.sum_le_sum fun a ha => by
          have := (Finset.mem_filter.mp ha).2
          omega
      _ ≤ ∑ a ∈ P, digits a :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ k * M := hsumP
  have h2T : 2 * T.card ≤ M := by
    by_contra hgt
    have : M + 1 ≤ 2 * T.card := by omega
    have : L = 2 * k := rfl
    nlinarith
  have hST : S.card + T.card = M := Finset.card_filter_add_card_filter_not _
  have hS_sub : S ⊆ Finset.range (2 ^ L) := by
    intro a ha
    rw [Finset.mem_range]
    have hdig : Nat.log 2 a + 1 ≤ L := (Finset.mem_filter.mp ha).2
    exact (Nat.lt_pow_succ_log_self (by norm_num) a).trans_le
      (Nat.pow_le_pow_right (by norm_num) hdig)
  have hS_card : S.card ≤ 2 ^ L :=
    (Finset.card_le_card hS_sub).trans_eq (Finset.card_range _)
  have hM : M ≤ 2 * 2 ^ L := by omega
  have hrate_le : rate n ≤ D * (B * (2 * 2 ^ L)) :=
    hrate.trans ((Nat.mul_le_mul_left D hlen).trans
      (Nat.mul_le_mul_left D (Nat.mul_le_mul_left B hM)))
  omega
