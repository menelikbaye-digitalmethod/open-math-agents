import OMAStatements.S_arxiv_2406_20032
import Mathlib

-- Problem: the graceful chromatic number of K_n is a(n), OEIS A065825 (arXiv:2406.20032,
-- Section 2, Laavanya and Devi Yamini).
-- Upstream: statements/arxiv-2406.20032.lean (declaration OMA.S_arxiv_2406_20032.main)
-- Proof: in K_n any three distinct vertices form a path, so a coloring is graceful exactly when
-- it is injective with a 3-AP-free set of values (Theorem 2.4). An n-element 3-AP-free subset
-- of {1, ..., a(n)} enumerated in order is a graceful a(n)-coloring, and the values of a
-- graceful k-coloring form an n-element 3-AP-free subset of {1, ..., k}. The powers of two
-- show that the set defining a(n) is non-empty.

namespace OMA.P_arxiv_2406_20032

open Finset OMA.S_arxiv_2406_20032

theorem two_pow_key {a b : ℕ} (h : a < b) : 2 * 2 ^ a ≤ 2 ^ b := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) h

theorem pow_two_apfree (i j l : ℕ) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    |((2 ^ j : ℕ) : ℤ) - ((2 ^ i : ℕ) : ℤ)| ≠ |((2 ^ l : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ)| := by
  have hx : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hy : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hz : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  intro h
  rcases abs_eq_abs.1 h with h | h <;>
  rcases Nat.lt_or_gt_of_ne hij with h1 | h1 <;>
  rcases Nat.lt_or_gt_of_ne hjl with h2 | h2 <;>
  rcases Nat.lt_or_gt_of_ne hil with h3 | h3 <;>
  · have k1 := two_pow_key h1
    have k2 := two_pow_key h2
    have k3 := two_pow_key h3
    generalize 2 ^ i = x at *
    generalize 2 ^ j = y at *
    generalize 2 ^ l = z at *
    omega

theorem a_mem (q : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (a q) ∧ S.card = q ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → j ≠ l → i ≠ l → |(j : ℤ) - i| ≠ |(l : ℤ) - j| := by
  apply Nat.sInf_mem (s := {k | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 k ∧ S.card = q ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → j ≠ l → i ≠ l → |(j : ℤ) - i| ≠ |(l : ℤ) - j|})
  refine ⟨2 ^ q, (range q).image (fun i => 2 ^ i), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hi
    rw [mem_Icc]
    exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) hi.le⟩
  · rw [card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)), card_range]
  · intro x hx y hy z hz hxy hyz hxz
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    obtain ⟨l, -, rfl⟩ := mem_image.1 hz
    exact pow_two_apfree i j l (fun h => hxy (h ▸ rfl)) (fun h => hyz (h ▸ rfl))
      (fun h => hxz (h ▸ rfl))

theorem graceful_exists (n : ℕ) :
    ∃ f : Fin n → ℕ, IsGracefulColoring (⊤ : SimpleGraph (Fin n)) (a n) f := by
  obtain ⟨S, hS, hcard, hap⟩ := a_mem n
  let e := S.orderEmbOfFin hcard
  have hmem : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem hcard i
  refine ⟨fun v => e v, ?_, ?_, ?_⟩
  · intro v
    have := hS (hmem v)
    rw [mem_Icc] at this
    exact this
  · intro u v huv h
    exact (SimpleGraph.top_adj u v).1 huv (e.injective h)
  · intro u w v huw hwv huv
    have h1 : u ≠ w := (SimpleGraph.top_adj u w).1 huw
    have h2 : w ≠ v := (SimpleGraph.top_adj w v).1 hwv
    have := hap (e u) (hmem _) (e w) (hmem _) (e v) (hmem _)
      (fun h => h1 (e.injective h)) (fun h => h2 (e.injective h)) (fun h => huv (e.injective h))
    rwa [abs_sub_comm ((e w : ℕ) : ℤ)] at this

theorem upper (n : ℕ) : gracefulChromaticNumber (⊤ : SimpleGraph (Fin n)) ≤ a n :=
  Nat.sInf_le (graceful_exists n)

theorem lower (n : ℕ) : a n ≤ gracefulChromaticNumber (⊤ : SimpleGraph (Fin n)) := by
  classical
  obtain ⟨f, hr, hp, he⟩ : ∃ f : Fin n → ℕ, IsGracefulColoring (⊤ : SimpleGraph (Fin n))
      (gracefulChromaticNumber (⊤ : SimpleGraph (Fin n))) f :=
    Nat.sInf_mem (s := {k | ∃ f : Fin n → ℕ, IsGracefulColoring (⊤ : SimpleGraph (Fin n)) k f})
      ⟨_, graceful_exists n⟩
  have hinj : Function.Injective f := by
    intro u v h
    by_contra huv
    exact hp u v ((SimpleGraph.top_adj u v).2 huv) h
  apply Nat.sInf_le
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, -, rfl⟩ := mem_image.1 hx
    rw [mem_Icc]
    exact hr v
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro i hi j hj l hl hij hjl hil
    obtain ⟨u, -, rfl⟩ := mem_image.1 hi
    obtain ⟨w, -, rfl⟩ := mem_image.1 hj
    obtain ⟨v, -, rfl⟩ := mem_image.1 hl
    have huw : u ≠ w := fun h => hij (h ▸ rfl)
    have hwv : w ≠ v := fun h => hjl (h ▸ rfl)
    have huv : u ≠ v := fun h => hil (h ▸ rfl)
    have := he u w v ((SimpleGraph.top_adj u w).2 huw) ((SimpleGraph.top_adj w v).2 hwv) huv
    rwa [abs_sub_comm ((f u : ℕ) : ℤ)] at this

end OMA.P_arxiv_2406_20032

open OMA.P_arxiv_2406_20032 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_20032.main :=
  fun n => le_antisymm (upper n) (lower n)
