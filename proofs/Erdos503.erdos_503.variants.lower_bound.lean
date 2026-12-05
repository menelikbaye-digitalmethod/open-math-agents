import FormalConjectures.ErdosProblems.«503»

-- Problem: Erdős Problem 503 — lower bound
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Take a regular simplex g_0..g_n in ℝ^n with edge √2; the points g_i + g_j form a
-- two-distance set of size C(n+1,2), and every two-distance set is isosceles.

open scoped EuclideanGeometry
open Finset

namespace OMA

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cr (a b c d : E) (h1 : ‖a - d‖ ^ 2 = 2) (h2 : ‖c - b‖ ^ 2 = 2)
    (h3 : ‖a - b‖ ^ 2 = 2) (h4 : ‖c - d‖ ^ 2 = 2) : inner ℝ (a - c) (b - d) = 0 := by
  rw [norm_sub_sq_real] at h1 h2 h3 h4
  simp only [inner_sub_left, inner_sub_right]
  linarith

theorem ss (x a b : E) (h : ‖a - b‖ ^ 2 = 2) : ‖(x + a) - (x + b)‖ ^ 2 = 2 := by
  rw [add_sub_add_left_eq_sub]; exact h

theorem sd (a b c d : E) (h1 : ‖a - d‖ ^ 2 = 2) (h2 : ‖c - b‖ ^ 2 = 2)
    (h3 : ‖a - b‖ ^ 2 = 2) (h4 : ‖c - d‖ ^ 2 = 2) (h5 : ‖a - c‖ ^ 2 = 2) (h6 : ‖b - d‖ ^ 2 = 2) :
    ‖(a + b) - (c + d)‖ ^ 2 = 4 := by
  have : (a + b) - (c + d) = (a - c) + (b - d) := by abel
  rw [this, norm_add_sq_real, cr a b c d h1 h2 h3 h4, h5, h6]
  norm_num

/-- Squared distance between two distinct pair-sums is 2 or 4. -/
theorem pq {N : ℕ} (g : Fin N → E) (hg : ∀ a b, a ≠ b → ‖g a - g b‖ ^ 2 = 2)
    (s t : Finset (Fin N)) (hs : s.card = 2) (ht : t.card = 2) (st : s ≠ t) :
    ‖(∑ a ∈ s, g a) - (∑ a ∈ t, g a)‖ ^ 2 = 2 ∨ ‖(∑ a ∈ s, g a) - (∑ a ∈ t, g a)‖ ^ 2 = 4 := by
  obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp hs
  obtain ⟨k, l, kl, rfl⟩ := card_eq_two.mp ht
  rw [sum_pair ij, sum_pair kl]
  by_cases ik : i = k
  · subst ik
    have jl : j ≠ l := fun h => st (by rw [h])
    exact Or.inl (ss _ _ _ (hg j l jl))
  by_cases il : i = l
  · subst il
    have jk : j ≠ k := fun h => st (by rw [h, pair_comm])
    left
    rw [add_comm (g k) (g i)]
    exact ss _ _ _ (hg j k jk)
  by_cases jk : j = k
  · subst jk
    left
    rw [add_comm (g i) (g j)]
    exact ss _ _ _ (hg i l il)
  by_cases jl : j = l
  · subst jl
    left
    rw [add_comm (g i) (g j), add_comm (g k) (g j)]
    exact ss _ _ _ (hg i k ik)
  right
  exact sd _ _ _ _ (hg i l il) (hg k j (Ne.symm jk)) (hg i j ij) (hg k l kl)
    (hg i k ik) (hg j l jl)

theorem ds (x y : E) (c : ℝ) (h : ‖x - y‖ ^ 2 = c) : dist x y = Real.sqrt c := by
  rw [dist_eq_norm, ← h, Real.sqrt_sq (norm_nonneg _)]

/-- The pair-sums of a regular simplex form an isosceles set of size `C(N,2)`. -/
theorem sx {N : ℕ} (hN : 2 ≤ N) (g : Fin N → E)
    (hg : ∀ a b, a ≠ b → ‖g a - g b‖ ^ 2 = 2) :
    ∃ A : Set E, A.IsIsosceles ∧ A.ncard = N.choose 2 := by
  classical
  set P : Finset (Finset (Fin N)) := powersetCard 2 univ with hP
  set f : Finset (Fin N) → E := fun s => ∑ a ∈ s, g a with hf
  have hv : ∀ s ∈ P, ∀ t ∈ P, s ≠ t → dist (f s) (f t) = Real.sqrt 2 ∨ dist (f s) (f t) = Real.sqrt 4 := by
    intro s hs t ht st
    rw [hP, mem_powersetCard] at hs ht
    exact (pq g hg s t hs.2 ht.2 st).imp (ds _ _ _) (ds _ _ _)
  have hi : Set.InjOn f (P : Set (Finset (Fin N))) := by
    intro s hs t ht hfst
    by_contra hn
    have h := hv s hs t ht hn
    rw [hfst, dist_self] at h
    rcases h with h|h <;> linarith
      [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2), Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 4)]
  refine ⟨((P.image f : Finset E) : Set E), ⟨?_, ?_⟩, ?_⟩
  · have hp : 0 < P.card := by
      rw [hP, card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.choose_pos hN
    obtain ⟨s, hs⟩ := card_pos.mp hp
    exact ⟨⟨f s, mem_coe.mpr (mem_image_of_mem f hs)⟩⟩
  · intro x hx y hy z hz hxy hyz hxz
    rw [mem_coe, mem_image] at hx hy hz
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨u, hu, rfl⟩ := hz
    have h1 := hv s hs t ht (fun h => hxy (by rw [h]))
    have h2 := hv t ht u hu (fun h => hyz (by rw [h]))
    have h3 := hv u hu s hs (fun h => hxz (by rw [h]))
    unfold IsIsosceles
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals first
      | exact Or.inl (h1.trans h2.symm)
      | exact Or.inr (Or.inl (h2.trans h3.symm))
      | exact Or.inr (Or.inr (h3.trans h1.symm))
  · rw [Set.ncard_coe_finset, card_image_of_injOn hi, hP, card_powersetCard,
      card_univ, Fintype.card_fin]

/-- The simplex vertices. -/
noncomputable def gg (n : ℕ) (a : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  if h : (a : ℕ) < n then EuclideanSpace.single ⟨a, h⟩ (1 : ℝ)
  else WithLp.toLp 2 (fun _ : Fin n => (1 + Real.sqrt (n + 1)) / n)

theorem te (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * ((1 + Real.sqrt (n + 1)) / n) ^ 2 - 2 * ((1 + Real.sqrt (n + 1)) / n) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  field_simp
  nlinarith

theorem gs (n : ℕ) (hn : 1 ≤ n) (a b : Fin (n + 1)) (hab : a ≠ b) :
    ‖gg n a - gg n b‖ ^ 2 = 2 := by
  classical
  have ky : ∀ a b : Fin (n + 1), (a : ℕ) < (b : ℕ) → ‖gg n a - gg n b‖ ^ 2 = 2 := by
    intro a b lt
    have ha : (a : ℕ) < n := by have := b.2; omega
    rw [EuclideanSpace.real_norm_sq_eq]
    by_cases hb : (b : ℕ) < n
    · simp only [gg, dif_pos ha, dif_pos hb, PiLp.sub_apply, PiLp.single_apply]
      have hn : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := by
        intro h; rw [Fin.mk.injEq] at h; omega
      have ht : ∀ i : Fin n, ((if i = ⟨a, ha⟩ then (1 : ℝ) else 0) - (if i = ⟨b, hb⟩ then 1 else 0)) ^ 2
          = (if i = ⟨a, ha⟩ then (1 : ℝ) else 0) + (if i = ⟨b, hb⟩ then 1 else 0) := by
        intro i
        split_ifs with h₁ h₂ <;> norm_num
        exact hn (h₁.symm.trans h₂)
      simp only [ht, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      norm_num
    · simp only [gg, dif_pos ha, dif_neg hb, PiLp.sub_apply, PiLp.single_apply]
      have hu : ∀ t : ℝ, ∑ x : Fin n, ((if x = ⟨a, ha⟩ then (1 : ℝ) else 0) - t) ^ 2
          = 1 - 2 * t + n * t ^ 2 := by
        intro t
        have ht : ∀ i : Fin n, ((if i = ⟨a, ha⟩ then (1 : ℝ) else 0) - t) ^ 2
            = (if i = ⟨a, ha⟩ then (1 - 2 * t : ℝ) else 0) + t ^ 2 := by
          intro i
          split_ifs <;> ring
        simp only [ht, sum_add_distrib, sum_ite_eq', mem_univ, if_true,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (hu _).trans ?_
      have := te n hn
      linarith
  rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
  · exact ky a b h
  · rw [← neg_sub, norm_neg]; exact ky b a h

end OMA

theorem OMA.solution : type_of% @Erdos503.erdos_503.variants.lower_bound := by
  intro n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨({0} : Set (ℝ^0)).ncard, ⟨{0}, ⟨⟨⟨0, rfl⟩⟩, ?_⟩, rfl⟩, by simp⟩
    intro x hx y hy z hz hxy
    exact absurd (hx.trans hy.symm) hxy
  · obtain ⟨A, hA, hcard⟩ := OMA.sx (N := n + 1) (by omega) (OMA.gg n)
      (OMA.gs n hn)
    exact ⟨A.ncard, ⟨A, hA, rfl⟩, by rw [hcard]⟩
