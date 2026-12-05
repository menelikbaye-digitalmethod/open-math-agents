import FormalConjectures.ErdosProblems.«500»

-- Problem: Erdős Problem 500 — lower bound
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/500.lean:63 (declaration Erdos500.erdos_500.variants.lower_bound)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Finset

private def col {n : ℕ} (v : Fin n) : Fin 3 := ⟨v.1 % 3, by omega⟩
private abbrev F {n : ℕ} (e : Finset (Fin n)) (i : Fin 3) := e.filter (col · = i)
private abbrev ok (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 1) ∨ (b = 2 ∧ c = 1) ∨ (c = 2 ∧ a = 1)

theorem OMA.solution : type_of% @Erdos500.erdos_500.variants.lower_bound := by
  intro ε hε
  by_cases hε' : 5 / 9 ≤ ε
  · exact .of_forall fun n =>
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  obtain ⟨K, hK⟩ := exists_nat_ge (3 / ε + 1)
  refine eventually_atTop.mpr ⟨3 * K, fun n hn => ?_⟩
  set m := n / 3
  have hcomb : (m * (m * m) + 3 * (m.choose 2 * m) : ℝ) ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
    norm_cast
    let H := ((univ : Finset (Fin n)).powersetCard 3).filter
      fun e => ok (F e 0).card (F e 1).card (F e 2).card
    have hsum (S : Finset (Fin n)) : (F S 0).card + (F S 1).card + (F S 2).card = S.card := by
      simpa [Fin.sum_univ_three] using
        (card_eq_sum_card_fiberwise (f := col) (s := S) (t := univ) fun _ _ => mem_univ _).symm
    have hno : ¬ H.ContainsCompleteHypergraph 3 4 := by
      rintro ⟨S, hS, hsub⟩
      have hs := (hsum S).trans hS
      have hb (j : Fin 3) (hj : 0 < (F S j).card) :
          let c i := (F S i).card - if j = i then 1 else 0
          ok (c 0) (c 1) (c 2) := by
        obtain ⟨v, hv⟩ := card_pos.mp hj
        rw [mem_filter] at hv
        have her i : (F (S.erase v) i).card = (F S i).card - if col v = i then 1 else 0 := by
          rw [F, filter_erase]; split_ifs with hi
          · exact card_erase_of_mem (mem_filter.mpr ⟨hv.1, hi⟩)
          · simp [erase_eq_of_notMem, hi]
        simpa [her, hv.2] using (mem_filter.mp (hsub (mem_powersetCard.mpr
          ⟨erase_subset v S, by rw [card_erase_of_mem hv.1, hS]⟩))).2
      have := hb 0; have := hb 1; have := hb 2
      simp only [Fin.reduceEq, ↓reduceIte] at *; omega
    let e (c : Fin 3) (i : Fin m) : Fin n := ⟨3 * i.1 + c.1, by omega⟩
    have hce c i : col (e c i) = c := Fin.ext (by dsimp [col, e]; omega)
    have he c : Function.Injective (e c) := fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)
    have hs {c a b} (h : ({e c a} : Finset (Fin n)) = {e c b}) : a = b :=
      he c (singleton_injective h)
    let D : Finset ((Fin m × Fin m × Fin m) ⊕ (Fin 3 × Finset (Fin m) × Fin m)) :=
      univ.disjSum (univ ×ˢ univ.powersetCard 2 ×ˢ univ)
    let g : (Fin m × Fin m × Fin m) ⊕ (Fin 3 × Finset (Fin m) × Fin m) → Finset (Fin n)
      | .inl (i, j, k) => {e 0 i, e 1 j, e 2 k}
      | .inr (c, P, k) => insert (e (c + 1) k) (P.image (e c))
    have hL i j k r : F (g (.inl (i, j, k))) r =
        if r = 0 then {e 0 i} else if r = 1 then {e 1 j} else {e 2 k} := by
      fin_cases r <;> simp [g, filter_insert, filter_singleton, hce]
    have hR c P k r : F (g (.inr (c, P, k))) r =
        if r = c then P.image (e c) else if r = c + 1 then {e (c + 1) k} else ∅ := by
      fin_cases c <;> fin_cases r <;> simp [g, filter_insert, filter_image, hce]
    have hsub : ∀ x ∈ D, g x ∈ H := by
      rintro (⟨i, j, k⟩ | ⟨c, P, k⟩) hx <;>
        simp only [H, mem_filter, mem_powersetCard, subset_univ, true_and] <;> rw [← hsum]
      · simp [hL, ok]
      · simp [D] at hx; fin_cases c <;> simp [hR, card_image_of_injective _ (he _), hx, ok]
    have hinj : Set.InjOn g D := by
      intro x _ y hy h
      have hf r : F (g x) r = F (g y) r := congrArg (F · r) h
      rcases x with ⟨i, j, k⟩ | ⟨c, P, k⟩ <;> rcases y with ⟨i', j', k'⟩ | ⟨c', P', k'⟩
      · simp [hs (by simpa [hL] using hf 0), hs (by simpa [hL] using hf 1),
          hs (by simpa [hL] using hf 2)]
      · have hc := congrArg card (hf (c' + 2)); fin_cases c' <;> simp [hL, hR] at hc
      · have hc := congrArg card (hf (c + 2)); fin_cases c <;> simp [hL, hR] at hc
      · simp [D] at hy
        have hcc : c = c' := by
          have hc := congrArg card (hf (c + 2))
          fin_cases c <;> fin_cases c' <;> simp [hR, card_image_of_injective _ (he _), hy] at hc ⊢
        subst hcc
        have hne : c + 1 ≠ c := by fin_cases c <;> decide
        simp [image_injective (he c) (by simpa [hR] using hf c),
          hs (by simpa [hR, hne] using hf (c + 1))]
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    refine le_trans ?_ (le_sup (f := card) (b := H)
      (by simp only [mem_filter, mem_powerset]; exact ⟨filter_subset _ _, hno⟩))
    have hcard := card_le_card (image_subset_iff.mpr hsub)
    rw [card_image_of_injOn hinj] at hcard; simpa [D] using hcard
  have hm : 3 / ε + 1 ≤ (m : ℝ) := hK.trans (by exact_mod_cast (by omega : K ≤ m))
  have hεm : 3 ≤ ε * m := by
    have : 3 / ε ≤ (m : ℝ) := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  have h2 : 2 * (m.choose 2 : ℝ) = m * (m - 1) := by
    clear * -; induction m with | zero => simp | succ k ih => simp [Nat.choose_succ_succ]; linarith
  have hlo : (3 * (m : ℝ)) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr; exact_mod_cast Nat.mul_div_le n 3
  have h5 : (n : ℝ) ^ 3 ≤ 27 * (m : ℝ) ^ 3 + 98 * (m : ℝ) ^ 2 := by
    have : (n : ℝ) ^ 3 ≤ (3 * (m : ℝ) + 2) ^ 3 := by gcongr; exact_mod_cast (by omega : n ≤ 3 * m + 2)
    nlinarith [sq_nonneg (m : ℝ), div_pos (by norm_num : (0 : ℝ) < 3) hε]
  have hu : (5 / 9 - ε) * (6 * (n.choose 3 : ℝ)) ≤ (5 / 9 - ε) * (n : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n 3 ▸ n.descFactorial_le_pow 3))
      (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hεm (sq_nonneg (m : ℝ))]
