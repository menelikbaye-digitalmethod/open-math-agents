import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2
import Mathlib

/-!
# Step: a `k`-AP-free subset of `{1, …, N}` embeds in `ZMod p`, `2 N < p ≤ 4 N`, with only trivial progressions

For `k ≥ 5`, `N ≥ 2` and a `k`-AP-free `S ⊆ {1, …, N}` there are a prime `2 N < p ≤ 4 N` and `T ⊆ ZMod p` with
`|T| = |S|` such that the pairs `(x, y)` with `x + i y ∈ T` for all `i < k` number exactly `|S|`.

Proof. Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) gives `p`. Let `T` be the image of `S`; the
cast is injective on `S` because `N < p`. The pairs `(x, 0)` with `x ∈ T` are counted, and there are `|T|` of
them. A counted pair with `y ≠ 0` gives lifts `s i ∈ S` of `x + i y`; then `s (i + 2) + s i` and `2 s (i + 1)`
agree modulo `p` and are both at most `2 N < p`, so they are equal, `s i = s 0 + i (s 1 - s 0)` over the integers
with `s 1 ≠ s 0`, and `s` (or `s` read backwards) is a `k`-term progression in `S` (`core`).
-/

namespace E142Emb

/- Copied from this lane's accepted file for the step
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R1.H2` (our own bridge lemma there). -/
/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- A progression with nonzero difference in the image of `S ⊆ {1, …, N}` in `ZMod p`, `p > 2 N`, lifts to a
progression in `S`: the lifts `s i` satisfy `s (i + 2) + s i = 2 s (i + 1)` because both sides are below `p`. -/
lemma core {k N p : ℕ} (hk : 3 ≤ k) (hp : 2 * N < p) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S)
    (x y : ZMod p) (hy : y ≠ 0)
    (h : ∀ i < k, ∃ s ∈ S, ((s : ℕ) : ZMod p) = x + (i : ZMod p) * y) : False := by
  choose! s hsS hs using h
  have hb : ∀ i < k, 1 ≤ s i ∧ s i ≤ N := fun i hi => Finset.mem_Icc.1 (hS (hsS i hi))
  have hrec : ∀ i, i + 2 < k → s (i + 2) + s i = 2 * s (i + 1) := by
    intro i hi
    have e : ((s (i + 2) + s i : ℕ) : ZMod p) = ((2 * s (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hs (i + 2) hi, hs i (by omega), hs (i + 1) (by omega)]
      push_cast
      ring
    rw [ZMod.natCast_eq_natCast_iff'] at e
    have b0 := hb i (by omega)
    have b1 := hb (i + 1) (by omega)
    have b2 := hb (i + 2) hi
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  have hne : s 1 ≠ s 0 := by
    intro e
    apply hy
    have h1 := hs 1 (by omega)
    have h0 := hs 0 (by omega)
    rw [e, h0] at h1
    simpa using h1
  have hlin : ∀ i, i < k → (s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · interval_cases i
        · simp
        · push_cast
          ring
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
        have i0 := ih m (by omega) (by omega)
        have i1 := ih (m + 1) (by omega) (by omega)
        have r : ((s (m + 2) : ℤ)) + s m = 2 * s (m + 1) := by exact_mod_cast hrec m hi
        push_cast at i1 ⊢
        linear_combination r + 2 * i1 - i0
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · apply hfree (s (k - 1)) (s 0 - s 1) (by omega)
    intro i hi
    have e : s (k - 1) + i * (s 0 - s 1) = s (k - 1 - i) := by
      have a1 := hlin (k - 1) (by omega)
      have a2 := hlin (k - 1 - i) (by omega)
      have c : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
      zify [hlt.le]
      linear_combination a1 - a2 - ((s 1 : ℤ) - s 0) * c
    rw [e]
    exact hsS _ (by omega)
  · apply hfree (s 0) (s 1 - s 0) (by omega)
    intro i hi
    have e : s 0 + i * (s 1 - s 0) = s i := by
      have a := hlin i hi
      zify [hgt.le]
      linear_combination -a
    rw [e]
    exact hsS i hi

/-- Embedding of a `k`-AP-free `S ⊆ {1, …, N}` in `ZMod p` for a prime `2 N < p ≤ 4 N` (Bertrand): the image has
the same size and its only `k`-term progressions `(x, y)` are the trivial ones `(x, 0)`, `x` in the image. -/
theorem embed : ∀ (k N : ℕ) (S : Finset ℕ), 5 ≤ k → 2 ≤ N → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k →
    ∃ (p : ℕ) (_hp : Fact p.Prime), 2 * N < p ∧ p ≤ 4 * N ∧ ∃ T : Finset (ZMod p),
      T.card = S.card ∧ ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)).card = S.card := by
  intro k N S hk hN hS hfree
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hfree' := (isAPOfLengthFree_iff (by omega) _).1 hfree
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod p)) (S : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.1 (hS ha)
    have hb' := Finset.mem_Icc.1 (hS hb)
    have e : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) := hab
    rw [ZMod.natCast_eq_natCast_iff'] at e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  refine ⟨p, hfact, hlt, by omega, S.image (fun a : ℕ => (a : ZMod p)),
    Finset.card_image_of_injOn hinj, ?_⟩
  have hF : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z => ∀ i ∈ Finset.range k,
          z.1 + (i : ZMod p) * z.2 ∈ S.image (fun a : ℕ => (a : ZMod p)))) =
      (S.image (fun a : ℕ => (a : ZMod p))).image (fun x => (x, (0 : ZMod p))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      Finset.mem_range]
    constructor
    · intro h
      by_cases hy : y = 0
      · obtain ⟨a, ha, hax⟩ := h 0 (by omega)
        exact ⟨x, ⟨a, ha, by simpa using hax⟩, rfl, hy.symm⟩
      · exfalso
        exact core (by omega) hlt S hS hfree' x y hy (fun i hi => h i hi)
    · rintro ⟨x', ⟨a, ha, rfl⟩, rfl, rfl⟩
      intro i _
      exact ⟨a, ha, by simp⟩
  rw [hF, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    Finset.card_image_of_injOn hinj]

end E142Emb

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2.H2 :=
  E142Emb.embed
