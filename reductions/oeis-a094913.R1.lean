import OMAStatements.S_oeis_a094913
import Mathlib

/-! Reduction of A094913 = A006697 - 1 (Jovovic) to its two independent halves.

Write F n = sum over k in [1, n] of min (2^k, n - k + 1).
Proved here: every binary word of length n has at most F n distinct nonempty factors
(at most 2^k and at most n - k + 1 of each length k), so a n <= F n.
H1 (construction): some binary word of length n attains F n distinct nonempty factors
(Flaxman, Harrow and Sorkin, Strings with maximally many distinct subsequences and substrings).
H2 (factor complexity): the fixed point of a -> aab, b -> b has exactly F n + 1 factors
of length n. Numerically both hold for every n checked (n <= 15 for H1 by exhaustive search,
n <= 16 for H2 on a prefix of 8 million letters). -/

namespace OMA.A094913aux

theorem ncard_le_finset {s : Set (List Bool)} {t : Finset (List Bool)} (h : s ⊆ ↑t) :
    s.ncard ≤ t.card :=
  (Set.ncard_le_ncard h t.finite_toSet).trans_eq (Set.ncard_coe_finset t)

theorem infix_eq_take_drop {L v : List Bool} (h : v <:+: L) :
    ∃ i, i + v.length ≤ L.length ∧ v = (L.drop i).take v.length := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, by simp, ?_⟩
  simp

theorem card_len_le (L : List Bool) (k : ℕ) :
    Set.ncard {v : List Bool | v.length = k ∧ v <:+: L} ≤ min (2 ^ k) (L.length - k + 1) := by
  apply le_min
  · calc Set.ncard {v : List Bool | v.length = k ∧ v <:+: L}
        ≤ ((Finset.univ : Finset (Fin k → Bool)).image List.ofFn).card := by
          apply ncard_le_finset
          rintro v ⟨hv, -⟩
          simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
          refine ⟨fun i => v.get ⟨i, by omega⟩, ?_⟩
          apply List.ext_get <;> simp [hv]
      _ ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_image_le
      _ = 2 ^ k := by simp
  · calc Set.ncard {v : List Bool | v.length = k ∧ v <:+: L}
        ≤ ((Finset.range (L.length - k + 1)).image (fun i => (L.drop i).take k)).card := by
          apply ncard_le_finset
          rintro v ⟨hv, hinf⟩
          obtain ⟨i, hi, he⟩ := infix_eq_take_drop hinf
          simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
          exact ⟨i, by omega, by rw [he, hv]⟩
      _ ≤ (Finset.range (L.length - k + 1)).card := Finset.card_image_le
      _ = L.length - k + 1 := by simp

theorem ub (L : List Bool) :
    Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: L} ≤
      ∑ k ∈ Finset.Icc 1 L.length, min (2 ^ k) (L.length - k + 1) := by
  have hsub : {v : List Bool | v ≠ [] ∧ v <:+: L} ⊆
      ⋃ k ∈ Finset.Icc 1 L.length, {v : List Bool | v.length = k ∧ v <:+: L} := by
    rintro v ⟨hne, hinf⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq]
    refine ⟨v.length, ⟨?_, hinf.length_le⟩, rfl, hinf⟩
    exact List.length_pos_iff.mpr hne
  have hfin : (⋃ k ∈ Finset.Icc 1 L.length, {v : List Bool | v.length = k ∧ v <:+: L}).Finite := by
    apply Set.Finite.biUnion (Finset.finite_toSet _)
    intro k _
    apply Set.Finite.subset ((Finset.range (L.length + 1)).image (fun i => (L.drop i).take k)).finite_toSet
    rintro v ⟨hv, hinf⟩
    obtain ⟨i, hi, he⟩ := infix_eq_take_drop hinf
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i, by omega, by rw [he, hv]⟩
  calc Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: L}
      ≤ Set.ncard (⋃ k ∈ Finset.Icc 1 L.length, {v : List Bool | v.length = k ∧ v <:+: L}) :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ k ∈ Finset.Icc 1 L.length, Set.ncard {v : List Bool | v.length = k ∧ v <:+: L} :=
        Finset.set_ncard_biUnion_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun k _ => card_len_le L k)

end OMA.A094913aux

namespace OMA.R_oeis_a094913_R1

def H1 : Prop :=
  ∀ n : ℕ, ∃ u : Fin n → Bool,
    (∑ k ∈ Finset.Icc 1 n, min (2 ^ k) (n - k + 1)) ≤
      Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: List.ofFn u}

def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a094913.A006697 n = (∑ k ∈ Finset.Icc 1 n, min (2 ^ k) (n - k + 1)) + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094913.main := by
  intro h1 h2 n
  have hle : OMA.S_oeis_a094913.a n ≤ ∑ k ∈ Finset.Icc 1 n, min (2 ^ k) (n - k + 1) := by
    unfold OMA.S_oeis_a094913.a
    apply Finset.sup_le
    intro u _
    have := OMA.A094913aux.ub (List.ofFn u)
    simpa only [List.length_ofFn] using this
  have hge : ∑ k ∈ Finset.Icc 1 n, min (2 ^ k) (n - k + 1) ≤ OMA.S_oeis_a094913.a n := by
    obtain ⟨u, hu⟩ := h1 n
    unfold OMA.S_oeis_a094913.a
    exact hu.trans (Finset.le_sup (f := fun u : Fin n → Bool =>
      Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: List.ofFn u}) (Finset.mem_univ u))
  rw [h2 n, le_antisymm hle hge]

end OMA.R_oeis_a094913_R1
