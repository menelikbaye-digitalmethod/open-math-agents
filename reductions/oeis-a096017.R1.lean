import OMAStatements.S_oeis_a096017

-- Reduction oeis-a096017.R1 of A096017: Numbers n such that 4^k*n, for k >= 0, have a unique partition into three distinct positive squares.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a096017_R1

open OMA.S_oeis_a096017

private lemma square_sum_mod_eight_ne_seven (a b c : ℕ) :
    (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have h : ∀ x y z : Fin 8, (x.val ^ 2 + y.val ^ 2 + z.val ^ 2) % 8 ≠ 7 := by
    decide
  have h₀ := h ⟨a % 8, Nat.mod_lt _ (by decide)⟩
    ⟨b % 8, Nat.mod_lt _ (by decide)⟩ ⟨c % 8, Nat.mod_lt _ (by decide)⟩
  change ((a % 8) ^ 2 + (b % 8) ^ 2 + (c % 8) ^ 2) % 8 ≠ 7 at h₀
  have hres := (((Nat.mod_modEq a 8).pow 2).add ((Nat.mod_modEq b 8).pow 2)).add
    ((Nat.mod_modEq c 8).pow 2)
  rw [show _ = _ from hres] at h₀
  exact h₀

private lemma partitions3_eq_zero_of_mod_eight (n : ℕ) (hn : n % 8 = 7) :
    partitions3 n = 0 := by
  unfold partitions3
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have heq := (Finset.mem_filter.mp ht).2.2.2
  exact square_sum_mod_eight_ne_seven _ _ _ (heq.symm ▸ hn)

private lemma partitions3_eq_fast (n : ℕ) : partitions3 n =
    (((Finset.Icc 1 n.sqrt) ×ˢ (Finset.Icc 1 n.sqrt)).filter (fun p : ℕ × ℕ =>
      let c := Nat.sqrt (n - p.1 ^ 2 - p.2 ^ 2)
      p.1 < p.2 ∧ p.2 < c ∧ p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = n)).card := by
  unfold partitions3
  apply Finset.card_nbij' (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1))
    (fun p : ℕ × ℕ => (p.1, p.2, Nat.sqrt (n - p.1 ^ 2 - p.2 ^ 2)))
  · rintro ⟨a,b,c⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
    obtain ⟨⟨⟨ha, _⟩, ⟨hb, _⟩, _⟩, hab, hbc, heq⟩ := h
    have hres : n - a ^ 2 - b ^ 2 = c ^ 2 := by omega
    simp only [hres, Nat.sqrt_eq']
    exact ⟨⟨⟨ha, Nat.le_sqrt'.mpr (by omega)⟩, ⟨hb, Nat.le_sqrt'.mpr (by omega)⟩⟩,
      hab, hbc, heq⟩
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
    obtain ⟨⟨⟨ha, hna⟩, ⟨hb, hnb⟩⟩, hab, hbc, heq⟩ := h
    let c := Nat.sqrt (n - a ^ 2 - b ^ 2)
    have hcc : c ≤ n := (Nat.sqrt_le_self _).trans (by omega)
    exact ⟨⟨⟨ha, hna.trans (Nat.sqrt_le_self n)⟩, ⟨hb, hnb.trans (Nat.sqrt_le_self n)⟩,
      ⟨hb.trans hbc.le, hcc⟩⟩, hab, hbc, heq⟩
  · rintro ⟨a,b,c⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter] at h
    have hres : n - a ^ 2 - b ^ 2 = c ^ 2 := by
      have := h.2.2.2
      omega
    show (a, b, Nat.sqrt (n - a ^ 2 - b ^ 2)) = (a, b, c)
    rw [hres, Nat.sqrt_eq']
  · rintro ⟨a,b⟩ _
    rfl

/-- Class-number cutoff for discriminants of the form `-m` with `m ≡ 3 (mod 8)`.
A unique partition is primitive, and Gauss's primitive count with genus divisibility
forces class number at most four. Watkins's tables and the odd-conductor enumeration
bound the integer represented. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 8 = 3 → partitions3 n = 1 → n ≤ 2062

/-- Class-number cutoff for discriminants of the form `-4m`. The zero-coordinate
and repeated-coordinate corrections contribute one genus each when present.
A unique partition then forces class number at most twelve. -/
def H2 : Prop :=
  ∀ n : ℕ, (n % 4 = 1 ∨ n % 4 = 2) → partitions3 n = 1 → n ≤ 2062

/-- Finite audit of the square partition counts within the conductor cutoff. -/
def H3 : Prop :=
  ∀ n ≤ 2062, (¬ 4 ∣ n ∧
    (((Finset.Icc 1 n.sqrt) ×ˢ (Finset.Icc 1 n.sqrt)).filter (fun p : ℕ × ℕ =>
      let c := Nat.sqrt (n - p.1 ^ 2 - p.2 ^ 2)
      p.1 < p.2 ∧ p.2 < c ∧ p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = n)).card = 1) ↔ n ∈ ({14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507} : Set ℕ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a096017.main := by
  intro hodd heven hfinite
  have hcheck (n : ℕ) (hn : n ≤ 2062) := hfinite n hn
  simp only [← partitions3_eq_fast] at hcheck
  ext n
  change (¬ 4 ∣ n ∧ partitions3 n = 1) ↔ n ∈ ({14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507} : Set ℕ)
  have hlisted : n ∈ ({14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507} : Set ℕ) → n ≤ 2062 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  constructor
  · rintro ⟨hfour, hpart⟩
    have hmod : n % 4 ≠ 0 := fun h => hfour (Nat.dvd_of_mod_eq_zero h)
    have hbound : n ≤ 2062 := by
      by_cases h₀ : n % 8 = 3
      · exact hodd n h₀ hpart
      by_cases h₁ : n % 8 = 7
      · rw [partitions3_eq_zero_of_mod_eight n h₁] at hpart
        omega
      exact heven n (by omega) hpart
    exact (hcheck n hbound).mp ⟨hfour, hpart⟩
  · intro hn
    exact (hcheck n (hlisted hn)).mpr hn

end OMA.R_oeis_a096017_R1
