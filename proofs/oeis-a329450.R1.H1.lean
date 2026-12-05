import OMAReductions.R_oeis_a329450_R1
import Mathlib

/-!
# Injectivity of the greedy non-prime-sum sequence (OEIS A329450, H1)

We prove `OMA.R_oeis_a329450_R1.H1`: `Function.Injective a`.

At every step `n`, `(pre n).drop (n - 2)` contains at most two entries `x0, x1`. Choosing
`r ∈ {0, ..., 5}` with `r % 2 = x0 % 2` and `(r + x1) % 3 = 0`, every `k = 6 * (t + 1) + r`
satisfies `2 ∣ x0 + k` with `x0 + k ≥ 6` and `3 ∣ x1 + k` with `x1 + k ≥ 6`, so neither sum is
prime. Among `n + 1` such values, at least one does not appear in the length-`n` list `pre n`.
Hence the greedy set is always nonempty, so `a n ∉ pre n`, which yields `a i ≠ a j` for `i < j`.
-/

open OMA.S_oeis_a329450

namespace A329450H1Proof

private lemma exists_residue (a b : ℕ) :
    ∃ r < 6, r % 2 = a % 2 ∧ (b + r) % 3 = 0 := by
  have ha : a % 2 < 2 := Nat.mod_lt a (by omega)
  have hb : b % 3 < 3 := Nat.mod_lt b (by omega)
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha0 | ha1 <;>
    rcases (show b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 by omega) with hb0 | hb1 | hb2
  · exact ⟨0, by omega, by omega, by omega⟩
  · exact ⟨2, by omega, by omega, by omega⟩
  · exact ⟨4, by omega, by omega, by omega⟩
  · exact ⟨3, by omega, by omega, by omega⟩
  · exact ⟨5, by omega, by omega, by omega⟩
  · exact ⟨1, by omega, by omega, by omega⟩

private lemma extend_exists (L : List ℕ) :
    ∃ k ≤ 6 * L.length + 12,
      k ∉ L ∧ ∀ x ∈ L.drop (L.length - 2), ¬ (x + k).Prime := by
  let tail := L.drop (L.length - 2)
  have htlen : tail.length ≤ 2 := by
    simp only [tail, List.length_drop]
    omega
  let x0 := tail.getD 0 0
  let x1 := tail.getD 1 0
  obtain ⟨r, hr6, hr2, hr3⟩ := exists_residue x0 x1
  let f : ℕ → ℕ := fun t => 6 * (t + 1) + r
  have hfinj : Function.Injective f := fun t1 t2 h => by dsimp only [f] at h; omega
  let img := (Finset.range (L.length + 1)).image f
  have hcard_img : img.card = L.length + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  have hcard_L : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  have hnot_sub : ¬ img ⊆ L.toFinset := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨k, hk_img, hk_not⟩
  rw [Finset.mem_image] at hk_img
  rcases hk_img with ⟨t, ht, rfl⟩
  rw [Finset.mem_range] at ht
  rw [List.mem_toFinset] at hk_not
  refine ⟨f t, by dsimp only [f]; omega, hk_not, ?_⟩
  intro x hx
  change x ∈ tail at hx
  have hmem : x = x0 ∨ x = x1 := by
    cases htail : tail with
    | nil => simp [htail] at hx
    | cons a u =>
      cases u with
      | nil =>
        simp only [htail, List.mem_singleton] at hx
        left; simp [x0, htail, hx]
      | cons b v =>
        cases v with
        | nil =>
          simp only [htail, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · left; simp [x0, htail]
          · right; simp [x1, htail]
        | cons _ _ =>
          rw [htail] at htlen
          simp at htlen
  rcases hmem with rfl | rfl
  · intro hp
    have hdvd : 2 ∣ x0 + f t := by dsimp only [f]; omega
    have hgt : 2 < x0 + f t := by dsimp only [f]; omega
    have h2 : x0 + f t = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hdvd |>.symm
    omega
  · intro hp
    have hdvd : 3 ∣ x1 + f t := by dsimp only [f]; omega
    have hgt : 3 < x1 + f t := by dsimp only [f]; omega
    have h3 : x1 + f t = 3 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 hdvd |>.symm
    omega

private lemma pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [pre, ih]

private lemma a_eq_sInf (n : ℕ) :
    a n = sInf {k : ℕ | k ∉ pre n ∧ ∀ x ∈ (pre n).drop (n - 2), ¬ (x + k).Prime} := by
  simp [a, pre]

private lemma a_not_mem_pre (n : ℕ) : a n ∉ pre n := by
  rw [a_eq_sInf]
  obtain ⟨k, _, hk1, hk2⟩ := extend_exists (pre n)
  rw [pre_length] at hk2
  have hne : {k : ℕ | k ∉ pre n ∧ ∀ x ∈ (pre n).drop (n - 2), ¬ (x + k).Prime}.Nonempty :=
    ⟨k, hk1, hk2⟩
  exact (Nat.sInf_mem hne).1

private lemma mem_pre_of_lt {i n : ℕ} (h : i < n) : a i ∈ pre n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [pre, List.mem_append, List.mem_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (a_eq_sInf i)

end A329450H1Proof

theorem OMA.solution : OMA.R_oeis_a329450_R1.H1 := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hmem : a i ∈ pre j := A329450H1Proof.mem_pre_of_lt hlt
    rw [hij] at hmem
    exact A329450H1Proof.a_not_mem_pre j hmem
  · rfl
  · exfalso
    have hmem : a j ∈ pre i := A329450H1Proof.mem_pre_of_lt hgt
    rw [← hij] at hmem
    exact A329450H1Proof.a_not_mem_pre i hmem
