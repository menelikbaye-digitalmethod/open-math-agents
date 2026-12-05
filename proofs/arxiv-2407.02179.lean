import OMAStatements.S_arxiv_2407_02179
import Mathlib

-- Problem: chi(G^2) <= chi_g(G) <= a(chi(G^2)) with a = OEIS A065825 (arXiv:2407.02179, Theorem 2,
-- Antony, Laavanya and Devi Yamini).
-- Upstream: statements/arxiv-2407.02179.lean (declaration OMA.S_arxiv_2407_02179.main)
-- Proof: a graceful coloring gives equal colors to no two vertices at distance one or two, so it
-- is a coloring of the square. Conversely compose a coloring of the square with q colors with an
-- enumeration of a q-element subset of {1, ..., a(q)} free of three-term progressions; three
-- vertices u, w, v on a path get three distinct colors, so |f u - f w| and |f w - f v| differ.
-- The powers of two show that the set defining a(q) is non-empty.

namespace OMA.P_arxiv_2407_02179

open Finset OMA.S_arxiv_2407_02179

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem square_adj {u v : Fin n} : (square G).Adj u v ↔ u ≠ v ∧
    ((G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) ∨ (G.Adj v u ∨ ∃ w, G.Adj v w ∧ G.Adj w u)) := by
  unfold square
  rw [SimpleGraph.fromRel_adj]

theorem two_pow_key {a b : ℕ} (h : a < b) : 2 * 2 ^ a ≤ 2 ^ b := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) h

/-- Three distinct powers of two never satisfy `|x - y| = |y - z|`. -/
theorem pow_two_apfree (i j l : ℕ) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    |((2 ^ i : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ)| ≠ |((2 ^ j : ℕ) : ℤ) - ((2 ^ l : ℕ) : ℤ)| := by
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
    ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → j ≠ l → i ≠ l → |(i : ℤ) - j| ≠ |(j : ℤ) - l| := by
  apply Nat.sInf_mem (s := {k | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 k ∧ S.card = q ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → j ≠ l → i ≠ l → |(i : ℤ) - j| ≠ |(j : ℤ) - l|})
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

theorem square_colorable : (square G).Colorable (squareChromaticNumber G) :=
  Nat.sInf_mem (s := {q | (square G).Colorable q}) ⟨_, (square G).colorable_of_fintype⟩

/-- The composed coloring is graceful. -/
theorem graceful_exists :
    ∃ f : Fin n → ℕ, IsGracefulColoring G (a (squareChromaticNumber G)) f := by
  set q := squareChromaticNumber G
  obtain ⟨c⟩ := (square_colorable : (square G).Colorable q)
  obtain ⟨S, hS, hcard, hap⟩ := a_mem q
  let e := S.orderEmbOfFin hcard
  have hmem : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem hcard i
  have hinj : ∀ {i j}, e i = e j → i = j := fun h => e.injective h
  have hsq : ∀ {u v}, (square G).Adj u v → c u ≠ c v := fun h => c.valid h
  refine ⟨fun v => e (c v), ?_, ?_, ?_⟩
  · intro v
    have := hS (hmem (c v))
    rw [mem_Icc] at this
    exact this
  · intro u v huv h
    exact hsq (square_adj.2 ⟨G.ne_of_adj huv, Or.inl (Or.inl huv)⟩) (hinj h)
  · intro u w v huw hwv huv
    have h1 : c u ≠ c w := hsq (square_adj.2 ⟨G.ne_of_adj huw, Or.inl (Or.inl huw)⟩)
    have h2 : c w ≠ c v := hsq (square_adj.2 ⟨G.ne_of_adj hwv, Or.inl (Or.inl hwv)⟩)
    have h3 : c u ≠ c v := hsq (square_adj.2 ⟨huv, Or.inl (Or.inr ⟨w, huw, hwv⟩)⟩)
    have := hap (e (c u)) (hmem _) (e (c w)) (hmem _) (e (c v)) (hmem _)
      (fun h => h1 (hinj h)) (fun h => h2 (hinj h)) (fun h => h3 (hinj h))
    rwa [abs_sub_comm ((e (c w) : ℕ) : ℤ)] at this

theorem graceful_mem : ∃ f : Fin n → ℕ, IsGracefulColoring G (gracefulChromaticNumber G) f :=
  Nat.sInf_mem (s := {k | ∃ f : Fin n → ℕ, IsGracefulColoring G k f})
    ⟨_, graceful_exists⟩

theorem lower : squareChromaticNumber G ≤ gracefulChromaticNumber G := by
  obtain ⟨f, hr, hp, he⟩ := (graceful_mem : ∃ f : Fin n → ℕ,
    IsGracefulColoring G (gracefulChromaticNumber G) f)
  apply Nat.sInf_le
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v - 1, by have := hr v; omega⟩) ?_⟩
  intro u v huv hc
  have hfe : f u = f v := by
    have h1 := hr u
    have h2 := hr v
    have := congrArg Fin.val hc
    simp only at this
    omega
  obtain ⟨hne, h⟩ := square_adj.1 huv
  rcases h with (h | ⟨w, huw, hwv⟩) | (h | ⟨w, hvw, hwu⟩)
  · exact hp u v h hfe
  · exact he u w v huw hwv hne (by rw [hfe])
  · exact hp v u h hfe.symm
  · exact he v w u hvw hwu (Ne.symm hne) (by rw [hfe])

theorem upper : gracefulChromaticNumber G ≤ a (squareChromaticNumber G) :=
  Nat.sInf_le graceful_exists

end OMA.P_arxiv_2407_02179

open OMA.P_arxiv_2407_02179 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_02179.main :=
  fun _ _ => ⟨lower, upper⟩
