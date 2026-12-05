import OMAReductions.R_Erdos162_erdos_162_R1

/-!
Reduction of the limit step of Erdős Problem 162.
At zero density the balanced-colouring condition is the inverse of the ordinary diagonal Ramsey
threshold. A limit for the diagonal Ramsey exponential growth then gives a limit at zero density.
The positive-density case remains a separate hypothesis.
Credit: @Nutcasey
-/

open Erdos162 Filter Finset SimpleGraph
open scoped Topology

namespace OMA.R_Erdos162_erdos_162_R1_H2_R1

private theorem colour_graph_adj {n : ℕ} (c : Sym2 (Fin n) → Bool)
    (b : Bool) (x y : Fin n) :
    (SimpleGraph.fromRel (fun x y => c s(x, y) = b)).Adj x y ↔ x ≠ y ∧ c s(x, y) = b := by
  have hswap : c s(y, x) = c s(x, y) := by rw [Sym2.eq_swap]
  simp [SimpleGraph.fromRel_adj, hswap]

theorem balance_zero_iff {n k : ℕ} (c : Sym2 (Fin n) → Bool) :
    IsBalancedAbove n 0 c k ↔ ∀ b, (SimpleGraph.fromRel (fun x y => c s(x, y) = b)).CliqueFree k := by
  classical
  constructor
  · intro h b H hClique
    have hPos := h H hClique.card_eq.ge (!b)
    have hCount : 0 < colourEdgeCount c H (!b) := by
      exact_mod_cast (by simpa only [zero_mul] using hPos :
        (0 : ℝ) < (colourEdgeCount c H (!b) : ℝ))
    obtain ⟨e, he⟩ := Finset.card_pos.mp hCount
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hmem, hdiag, hcolour⟩ := Finset.mem_filter.mp he
      obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hmem
      have hxy : x ≠ y := by simpa using hdiag
      have hadj := hClique.isClique hx hy hxy
      rw [colour_graph_adj] at hadj
      cases b <;> simp_all
  · intro h H hk b
    rw [zero_mul]
    by_contra! hCount
    have hzero : colourEdgeCount c H b = 0 := by exact_mod_cast hCount.antisymm (Nat.cast_nonneg _)
    unfold colourEdgeCount at hzero
    rw [Finset.card_eq_zero] at hzero
    obtain ⟨S, hSH, hS⟩ := Finset.exists_subset_card_eq hk
    apply h (!b) S
    refine ⟨?_, hS⟩
    intro x hx y hy hxy
    rw [colour_graph_adj]
    refine ⟨hxy, ?_⟩
    have hne : c s(x, y) ≠ b := by
      intro heq
      have hmem : s(x, y) ∈ H.sym2.filter (fun e => ¬e.IsDiag ∧ c e = b) :=
        Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hSH hx, hSH hy⟩,
          by simpa using hxy, heq⟩
      simp [hzero] at hmem
    cases b <;> simp_all

theorem colourGraph_compl {n : ℕ} (c : Sym2 (Fin n) → Bool) :
    SimpleGraph.fromRel (fun x y => c s(x, y) = false) = (SimpleGraph.fromRel (fun x y => c s(x, y) = true))ᶜ := by
  ext x y
  simp only [SimpleGraph.compl_adj, colour_graph_adj]
  cases c s(x, y) <;> simp

private theorem graph_has_colour {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ c : Sym2 (Fin n) → Bool, SimpleGraph.fromRel (fun x y => c s(x, y) = true) = G := by
  classical
  let c : Sym2 (Fin n) → Bool :=
    Sym2.lift ⟨fun x y => decide (G.Adj x y), fun x y => by simp [G.adj_comm x y]⟩
  refine ⟨c, ?_⟩
  ext x y
  rw [colour_graph_adj]
  simp [c, Sym2.lift_mk, and_iff_right_of_imp Adj.ne]

theorem threshold_iff {n k : ℕ} :
    Erdos162.F n 0 ≤ k ↔ ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  classical
  constructor
  · intro hk
    have hnonempty : {j : ℕ | ∃ c, IsBalancedAbove n 0 c j}.Nonempty :=
      ⟨n + 1, fun _ => true, isBalancedAbove_succ n 0 _⟩
    obtain ⟨c, hc⟩ := Nat.sInf_mem hnonempty
    have hbal : IsBalancedAbove n 0 c k := fun H hH => hc H (hk.trans hH)
    have hfree := (balance_zero_iff c).mp hbal
    exact ⟨_, hfree true, colourGraph_compl c ▸ hfree false⟩
  · rintro ⟨G, hG, hGc⟩
    apply Nat.sInf_le
    obtain ⟨c, hc⟩ := graph_has_colour G
    refine ⟨c, (balance_zero_iff _).mpr ?_⟩
    intro b
    cases b
    · rwa [colourGraph_compl, hc]
    · rwa [hc]

theorem forced_clique_iff {n k : ℕ} :
    k < Erdos162.F n 0 ↔
      ∀ G : SimpleGraph (Fin n), completeGraph (Fin k) ⊑ G ∨ completeGraph (Fin k) ⊑ Gᶜ := by
  classical
  rw [← not_le, threshold_iff]
  push Not
  simp only [← not_cliqueFree_iff_top_isContained]
  constructor
  · intro h G
    by_cases hG : G.CliqueFree k
    · exact Or.inr (h G hG)
    · exact Or.inl hG
  · intro h G hG
    exact (h G).resolve_left (not_not_intro hG)

theorem forced_clique_mono {m n k : ℕ} (hmn : m ≤ n)
    (h : ∀ G : SimpleGraph (Fin m), completeGraph (Fin k) ⊑ G ∨ completeGraph (Fin k) ⊑ Gᶜ)
    (G : SimpleGraph (Fin n)) :
    completeGraph (Fin k) ⊑ G ∨ completeGraph (Fin k) ⊑ Gᶜ := by
  let f := Fin.castLEEmb hmn
  have hcompl : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext x y
    change (x ≠ y ∧ ¬G.Adj (f x) (f y)) ↔ (f x ≠ f y ∧ ¬G.Adj (f x) (f y))
    simp [f.injective.ne_iff]
  rcases h (G.comap f) with h₁ | h₂
  · exact Or.inl (h₁.trans (SimpleGraph.Embedding.comap f G).isContained)
  · rw [hcompl] at h₂
    exact Or.inr (h₂.trans (SimpleGraph.Embedding.comap f Gᶜ).isContained)

theorem diagonal_le_iff {n k : ℕ} (hpos : 0 < SimpleGraph.diagonalRamsey k) :
    SimpleGraph.diagonalRamsey k ≤ n ↔ k < Erdos162.F n 0 := by
  rw [forced_clique_iff]
  change sInf {m : ℕ | ∀ G : SimpleGraph (Fin m),
    completeGraph (Fin k) ⊑ G ∨ completeGraph (Fin k) ⊑ Gᶜ} ≤ n ↔ _
  constructor
  · intro hn
    have hne : {m : ℕ | ∀ G : SimpleGraph (Fin m),
        completeGraph (Fin k) ⊑ G ∨ completeGraph (Fin k) ⊑ Gᶜ}.Nonempty := by
      by_contra! hempty
      change 0 < sInf {m : ℕ | ∀ G : SimpleGraph (Fin m),
        completeGraph (Fin k) ⊑ G ∨ completeGraph (Fin k) ⊑ Gᶜ} at hpos
      simp [hempty] at hpos
    exact forced_clique_mono hn (Nat.sInf_mem hne)
  · intro h
    exact Nat.sInf_le h

theorem inverse_threshold_limit {a : ℝ} (ha : 0 < a)
    (hlim : Tendsto (fun k : ℕ => Real.log (SimpleGraph.diagonalRamsey k) / (k : ℝ))
      atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (Erdos162.F n 0 : ℝ) / Real.log n) atTop (𝓝 a⁻¹) := by
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < SimpleGraph.diagonalRamsey k := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds (half_lt_self ha))] with k hk
    by_contra! h
    have hr : SimpleGraph.diagonalRamsey k = 0 := by omega
    simp [hr] at hk
    linarith
  have hF : Tendsto (fun n => Erdos162.F n 0) atTop atTop := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp hpos
    refine tendsto_atTop.2 fun m => ?_
    let k := max K m
    filter_upwards [eventually_ge_atTop (SimpleGraph.diagonalRamsey k)] with n hn
    exact (le_max_right K m).trans
      ((diagonal_le_iff (hK k (le_max_left K m))).mp hn).le
  have hPred : Tendsto (fun n => Erdos162.F n 0 - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hF
  have hFcast : Tendsto (fun n => (Erdos162.F n 0 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hF
  have hFrac : Tendsto (fun n => ((Erdos162.F n 0 - 1 : ℕ) : ℝ) / (Erdos162.F n 0 : ℝ))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n => 1 - (Erdos162.F n 0 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hFcast)
    refine ht.congr' ?_
    filter_upwards [hF.eventually (eventually_ge_atTop 2)] with n hn
    have hn' : 0 < (Erdos162.F n 0 : ℝ) := by exact_mod_cast (by omega : 0 < Erdos162.F n 0)
    rw [Nat.cast_sub (show 1 ≤ Erdos162.F n 0 by omega), Nat.cast_one, sub_div,
      div_self hn'.ne', one_div]
  have hlower : Tendsto (fun n => Real.log (SimpleGraph.diagonalRamsey (Erdos162.F n 0 - 1)) /
      (Erdos162.F n 0 : ℝ)) atTop (𝓝 a) := by
    have ht := (hlim.comp hPred).mul hFrac
    simp only [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [hPred.eventually (eventually_ge_atTop 1)] with n hn
    have hn' : (0 : ℝ) < ((Erdos162.F n 0 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Erdos162.F n 0 - 1)
    change Real.log (SimpleGraph.diagonalRamsey (Erdos162.F n 0 - 1)) /
      ((Erdos162.F n 0 - 1 : ℕ) : ℝ) *
      (((Erdos162.F n 0 - 1 : ℕ) : ℝ) / (Erdos162.F n 0 : ℝ)) = _
    rw [div_mul_div_cancel₀ hn'.ne']
  have hratio : Tendsto (fun n : ℕ => Real.log n / (Erdos162.F n 0 : ℝ)) atTop (𝓝 a) := by
    refine hlower.squeeze' (hlim.comp hF) ?_ ?_
    · filter_upwards [hPred.eventually hpos, hF.eventually (eventually_ge_atTop 2)] with n hR hn
      have hle := (diagonal_le_iff (n := n) hR).mpr (by omega)
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hR) (by exact_mod_cast hle)) (Nat.cast_nonneg _)
    · filter_upwards [hF.eventually hpos, eventually_ge_atTop 1] with n hR hn
      have hlt : n < SimpleGraph.diagonalRamsey (Erdos162.F n 0) :=
        lt_of_not_ge fun hle => (lt_irrefl _) ((diagonal_le_iff hR).mp hle)
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
          (by exact_mod_cast hlt.le)) (Nat.cast_nonneg _)
  simpa only [inv_div] using hratio.inv₀ ha.ne'

private theorem diagonal_log_limit_of_root {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k : ℕ => (SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 r)) :
    Tendsto (fun k : ℕ => Real.log (SimpleGraph.diagonalRamsey k) / (k : ℝ))
      atTop (𝓝 (Real.log r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ((Real.continuousAt_log hr0.ne').tendsto.comp hlim).congr' ?_
  filter_upwards [hlim.eventually (Ioi_mem_nhds hr), eventually_ge_atTop 1] with k hk hk1
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hR : 0 < (SimpleGraph.diagonalRamsey k : ℝ) := by
    by_contra! h
    have hzero := h.antisymm (Nat.cast_nonneg _)
    have hkroot : (1 : ℝ) < (SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)) := hk
    rw [hzero, Real.zero_rpow (one_div_pos.mpr hk0).ne'] at hkroot
    exact (by norm_num : ¬ (1 : ℝ) < 0) hkroot
  change Real.log ((SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) = _
  rw [Real.log_rpow hR, one_div, div_eq_mul_inv, mul_comm]

/-- Existence of the diagonal Ramsey growth limit asked for in Erdős Problem 77. -/
def H1 : Prop :=
  ∃ r : ℝ, 1 < r ∧ Tendsto (fun k : ℕ => (SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)))
    atTop (𝓝 r)

/-- Convergence for each strictly positive density below one half. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 → ∃ L : ℝ,
    Tendsto (fun n : ℕ => (Erdos162.F n α : ℝ) / Real.log n) atTop (𝓝 L)

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1.H2 := by
  intro hzero hpositive α hα hhalf
  rcases hα.eq_or_lt with hα | hα
  · subst α
    obtain ⟨r, hr, hlim⟩ := hzero
    exact ⟨(Real.log r)⁻¹, inverse_threshold_limit (Real.log_pos hr)
      (diagonal_log_limit_of_root hr hlim)⟩
  · exact hpositive α hα hhalf

end OMA.R_Erdos162_erdos_162_R1_H2_R1
