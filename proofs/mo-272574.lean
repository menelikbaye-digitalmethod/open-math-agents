import OMAStatements.S_mo_272574
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Proof of `OMA.S_mo_272574.main` (MathOverflow 272574 — Banach density of a sequence of spheres in
a virtually nilpotent group).

In fact, the inequality holds in *every* finitely generated group `(G, S)` (polynomial growth is
not even needed) with the explicit constant `c = #B_{m - 1}` (the growth function evaluated at
`m - 1`, independent of both `g` and `k`):

1. Given any `h ∈ B_k` with word length `r = |h| ≤ k`, choose a geodesic word `l` of length `r`
   in `S` representing `h`. Splitting `l` into its prefix of length `q = m * (r / m)` and suffix
   of length `r - q < m` gives `h = a * b` with `|a| = q` (so `a ∈ B_k ∩ A`) and `|b| = r - q ≤ m - 1`
   (so `b ∈ B_{m - 1}`).
2. Hence `B_k ⊆ (B_k ∩ A) · B_{m - 1}`, giving `#B_k ≤ #(B_k ∩ A) · #B_{m - 1}`, i.e.,
     `#B_{m - 1} · (#(B_k ∩ A) / #B_k) ≥ 1`.
3. Meanwhile `#(g B_k ∩ A) ≤ #(g B_k) ≤ #B_k`, so `#(g B_k ∩ A) / #B_k ≤ 1`.
Combining (2) and (3) yields the desired uniform bound with `c = #B_{m - 1} > 0`.
-/

namespace OMA.P_mo_272574

open OMA.S_mo_272574

private def wordLens {G : Type} [Group G] (S : Finset G) (g : G) : Set ℕ :=
  {r : ℕ | ∃ l : List G, l.length = r ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}

private lemma wordLens_nonempty {G : Type} [Group G] {S : Finset G}
    (hSym : ∀ s ∈ S, s⁻¹ ∈ S) (hGen : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    (wordLens S g).Nonempty := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hGen]; trivial
  refine Subgroup.closure_induction (p := fun x _ => (wordLens S x).Nonempty) ?_ ?_ ?_ ?_ hg
  · intro s hs
    exact ⟨1, [s], rfl, by simpa using hs, by simp⟩
  · exact ⟨0, [], rfl, by simp, by simp⟩
  · intro x y _ _ ⟨r₁, l₁, hl₁, hs₁, hp₁⟩ ⟨r₂, l₂, hl₂, hs₂, hp₂⟩
    refine ⟨r₁ + r₂, l₁ ++ l₂, by simp [hl₁, hl₂], ?_, by simp [hp₁, hp₂]⟩
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hs₁ s h1
    · exact hs₂ s h2
  · intro x _ ⟨r, l, hl, hs, hp⟩
    refine ⟨r, (l.map (·⁻¹)).reverse, by simp [hl], ?_, ?_⟩
    · intro s hs'
      rw [List.mem_reverse, List.mem_map] at hs'
      rcases hs' with ⟨t, ht, rfl⟩
      exact hSym t (hs t ht)
    · rw [← hp]
      clear hl hs hp
      induction l with
      | nil => simp
      | cons a t ih => simp [ih]

private lemma wordLen_spec {G : Type} [Group G] {S : Finset G}
    (hSym : ∀ s ∈ S, s⁻¹ ∈ S) (hGen : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ l : List G, l.length = wordLen S g ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g :=
  Nat.sInf_mem (wordLens_nonempty hSym hGen g)

private lemma wordLen_le_of_list {G : Type} [Group G] (S : Finset G) {l : List G}
    (hs : ∀ s ∈ l, s ∈ S) :
    wordLen S l.prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hs, rfl⟩

private lemma wordLen_one {G : Type} [Group G] (S : Finset G) : wordLen S (1 : G) = 0 :=
  Nat.eq_zero_of_le_zero (wordLen_le_of_list S (l := []) (by simp))

private lemma one_mem_wordBall {G : Type} [Group G] (S : Finset G) (k : ℕ) :
    (1 : G) ∈ wordBall S k := by
  simp [wordBall, wordLen_one]

private lemma wordLen_mul_le {G : Type} [Group G] {S : Finset G}
    (hSym : ∀ s ∈ S, s⁻¹ ∈ S) (hGen : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    wordLen S (x * y) ≤ wordLen S x + wordLen S y := by
  rcases wordLen_spec hSym hGen x with ⟨l₁, hl₁, hs₁, hp₁⟩
  rcases wordLen_spec hSym hGen y with ⟨l₂, hl₂, hs₂, hp₂⟩
  have hmem : ∀ s ∈ l₁ ++ l₂, s ∈ S := fun s hs =>
    (List.mem_append.mp hs).elim (hs₁ s) (hs₂ s)
  have hle := wordLen_le_of_list S hmem
  simpa [hl₁, hl₂, hp₁, hp₂] using hle

private lemma wordBall_finite {G : Type} [Group G] {S : Finset G}
    (hSym : ∀ s ∈ S, s⁻¹ ∈ S) (hGen : Subgroup.closure (S : Set G) = ⊤) :
    ∀ k : ℕ, (wordBall S k).Finite
  | 0 => by
    refine (Set.finite_singleton (1 : G)).subset ?_
    intro g hg
    have h0 : wordLen S g = 0 := Nat.eq_zero_of_le_zero hg
    rcases wordLen_spec hSym hGen g with ⟨l, hl, _, hp⟩
    rw [h0, List.length_eq_zero_iff] at hl
    subst hl
    simpa using hp.symm
  | k + 1 => by
    have ih := wordBall_finite hSym hGen k
    have hU : (wordBall S k ∪ ⋃ s ∈ (S : Set G), (fun h => s * h) '' wordBall S k).Finite :=
      ih.union (S.finite_toSet.biUnion fun s _ => ih.image (fun h => s * h))
    refine hU.subset ?_
    intro g hg
    rcases wordLen_spec hSym hGen g with ⟨l, hl, hs, hp⟩
    cases l with
    | nil =>
      left
      have : g = 1 := by simpa using hp.symm
      rw [this]
      exact one_mem_wordBall S k
    | cons s t =>
      right
      refine Set.mem_iUnion₂.mpr ⟨s, hs s (by simp), t.prod, ?_, by simpa using hp⟩
      have hts : ∀ u ∈ t, u ∈ S := fun u hu => hs u (List.mem_cons_of_mem s hu)
      have ht_le : wordLen S t.prod ≤ t.length := wordLen_le_of_list S hts
      have hlen : t.length + 1 = wordLen S g := by simpa using hl
      have hgk : wordLen S g ≤ k + 1 := hg
      show wordLen S t.prod ≤ k
      omega

private lemma wordBall_subset_mul_cover {G : Type} [Group G] {S : Finset G}
    (hSym : ∀ s ∈ S, s⁻¹ ∈ S) (hGen : Subgroup.closure (S : Set G) = ⊤)
    {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    wordBall S k ⊆
      (fun p : G × G => p.1 * p.2) ''
        ((wordBall S k ∩ sphereUnion S m) ×ˢ wordBall S (m - 1)) := by
  intro h hh
  rcases wordLen_spec hSym hGen h with ⟨l, hl, hs, hp⟩
  set r : ℕ := wordLen S h
  set q : ℕ := m * (r / m)
  have hm_pos : 0 < m := by omega
  have hq_le_r : q ≤ r := Nat.mul_div_le r m
  have hr_sub_q : r - q < m := by
    have hdiv := Nat.div_add_mod r m
    have hmod := Nat.mod_lt r hm_pos
    omega
  set l₁ : List G := l.take q
  set l₂ : List G := l.drop q
  have hl₁_len : l₁.length = q := by simp [l₁, hl, hq_le_r]
  have hl₂_len : l₂.length = r - q := by simp [l₂, hl]
  have hl₁_mem : ∀ s ∈ l₁, s ∈ S := fun s hmem => hs s (List.mem_of_mem_take hmem)
  have hl₂_mem : ∀ s ∈ l₂, s ∈ S := fun s hmem => hs s (List.mem_of_mem_drop hmem)
  have hprod : l₁.prod * l₂.prod = h := by
    rw [← List.prod_append, List.take_append_drop, hp]
  have ha_le : wordLen S l₁.prod ≤ q := by
    simpa [hl₁_len] using wordLen_le_of_list S hl₁_mem
  have hb_le : wordLen S l₂.prod ≤ r - q := by
    simpa [hl₂_len] using wordLen_le_of_list S hl₂_mem
  have htri : r ≤ wordLen S l₁.prod + wordLen S l₂.prod := by
    simpa [r, hprod] using wordLen_mul_le hSym hGen l₁.prod l₂.prod
  have ha_eq : wordLen S l₁.prod = q := by omega
  have hb_eq : wordLen S l₂.prod = r - q := by omega
  refine ⟨(l₁.prod, l₂.prod), ⟨⟨?_, ?_⟩, ?_⟩, hprod⟩
  · show wordLen S l₁.prod ≤ k
    have hrk : r ≤ k := hh
    omega
  · exact ⟨r / m, ha_eq⟩
  · show wordLen S l₂.prod ≤ m - 1
    omega

end OMA.P_mo_272574

theorem OMA.solution : type_of% @OMA.S_mo_272574.main := by
  open OMA.S_mo_272574 OMA.P_mo_272574 in
  intro G _ S hSym hGen _ m hm
  have hBm_fin : (wordBall S (m - 1)).Finite := wordBall_finite hSym hGen (m - 1)
  have hBm_pos : 0 < (wordBall S (m - 1)).ncard :=
    (Set.ncard_pos hBm_fin).mpr ⟨1, one_mem_wordBall S (m - 1)⟩
  refine ⟨((wordBall S (m - 1)).ncard : ℝ), Nat.cast_pos.mpr hBm_pos, ?_⟩
  intro g k
  have hBk_fin : (wordBall S k).Finite := wordBall_finite hSym hGen k
  have hBk_pos : 0 < (wordBall S k).ncard :=
    (Set.ncard_pos hBk_fin).mpr ⟨1, one_mem_wordBall S k⟩
  have hBk_posR : (0 : ℝ) < ((wordBall S k).ncard : ℝ) := Nat.cast_pos.mpr hBk_pos
  -- Upper bound on LHS: `#(g B_k ∩ A) ≤ #B_k`.
  have hLHS_le_nat : ((fun h => g * h) '' wordBall S k ∩ sphereUnion S m).ncard ≤
      (wordBall S k).ncard := by
    have h1 := Set.ncard_le_ncard
      (Set.inter_subset_left (s := (fun h => g * h) '' wordBall S k) (t := sphereUnion S m))
      (hBk_fin.image (fun h => g * h))
    exact le_trans h1 (Set.ncard_image_le hBk_fin)
  have hLHS_le_one :
      (((fun h => g * h) '' wordBall S k ∩ sphereUnion S m).ncard : ℝ) /
          ((wordBall S k).ncard : ℝ) ≤ 1 := by
    rw [div_le_one hBk_posR]
    exact Nat.cast_le.mpr hLHS_le_nat
  -- Lower bound on RHS: `#B_k ≤ #(B_k ∩ A) * #B_{m - 1}`.
  have hInt_fin : (wordBall S k ∩ sphereUnion S m).Finite :=
    hBk_fin.subset Set.inter_subset_left
  have hProd_fin : ((wordBall S k ∩ sphereUnion S m) ×ˢ wordBall S (m - 1)).Finite :=
    hInt_fin.prod hBm_fin
  have hcover_nat : (wordBall S k).ncard ≤
      (wordBall S k ∩ sphereUnion S m).ncard * (wordBall S (m - 1)).ncard := by
    have h1 := Set.ncard_le_ncard (wordBall_subset_mul_cover hSym hGen hm k)
      (hProd_fin.image (fun p : G × G => p.1 * p.2))
    have h2 := Set.ncard_image_le (f := fun p : G × G => p.1 * p.2) hProd_fin
    rw [Set.ncard_prod] at h2
    exact le_trans h1 h2
  have hRHS_ge_one :
      (1 : ℝ) ≤ ((wordBall S (m - 1)).ncard : ℝ) *
        (((wordBall S k ∩ sphereUnion S m).ncard : ℝ) / ((wordBall S k).ncard : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hBk_posR, one_mul, mul_comm]
    exact_mod_cast hcover_nat
  exact le_trans hLHS_le_one hRHS_ge_one
