import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5
import Mathlib

/-! A pole-free ball centered at a sample point retains a linear fraction of a finite sample. -/

/-! Finite angular cover and a strict distance comparison for one cone. -/

namespace OMA.MaxwellBallCone

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem exists_cone_centers :
    ∃ (K : ℕ) (c : Fin K → E), 0 < K ∧
      ∀ u : E, ‖u‖ = 1 → ∃ i, dist u (c i) < (1 : ℝ) / 3 := by
  classical
  have hCompact := isCompact_closedBall (0 : E) 1
  obtain ⟨T, _, hf, hcover⟩ := hCompact.finite_cover_balls
    (show 0 < (1 : ℝ) / 3 by norm_num)
  letI : Fintype T := hf.fintype
  let e := Fintype.equivFin T
  have hcenter (u : E) (hu : u ∈ Metric.closedBall (0 : E) 1) :
      ∃ t : T, dist u (t : E) < (1 : ℝ) / 3 := by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcover hu)
    obtain ⟨htT, hball⟩ := Set.mem_iUnion.mp ht
    exact ⟨⟨t, htT⟩, hball⟩
  obtain ⟨t₀, _⟩ := hcenter 0 (by simp)
  letI : Nonempty T := ⟨t₀⟩
  refine ⟨Fintype.card T, fun i => (e.symm i : E), Fintype.card_pos, ?_⟩
  intro u hu
  obtain ⟨t, ht⟩ := hcenter u (by simp [Metric.mem_closedBall, hu])
  exact ⟨e t, by simpa using ht⟩

noncomputable def unitDirection (p x : E) : E := ‖x - p‖⁻¹ • (x - p)

theorem unitDirection_norm {p x : E} (h : 0 < dist x p) :
    ‖unitDirection p x‖ = 1 := by
  have hn : 0 < ‖x - p‖ := by simpa [dist_eq_norm] using h
  rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne']

theorem dist_lt_of_close_directions {p x y : E}
    (hx : 0 < dist x p) (hy : 0 < dist y p) (hyr : dist y p ≤ dist x p)
    (hang : dist (unitDirection p x) (unitDirection p y) < 1) :
    dist x y < dist x p := by
  let r := ‖x - p‖
  let s := ‖y - p‖
  let u := unitDirection p x
  let v := unitDirection p y
  have hr : 0 < r := by simpa [r, dist_eq_norm] using hx
  have hs : 0 < s := by simpa [s, dist_eq_norm] using hy
  have hsr : s ≤ r := by simpa [r, s, dist_eq_norm] using hyr
  have hu : ‖u‖ = 1 := unitDirection_norm hx
  have huv : ‖v - u‖ < 1 := by simpa [dist_eq_norm, u, v, norm_sub_rev] using hang
  have hxu : r • u = x - p := by
    dsimp [u, r, unitDirection]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hyv : s • v = y - p := by
    dsimp [v, s, unitDirection]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsplit : y - x = (s - r) • u + s • (v - u) := by
    rw [sub_smul, smul_sub, hxu, hyv]
    abel
  rw [dist_comm x y, dist_eq_norm, hsplit]
  change ‖(s - r) • u + s • (v - u)‖ < r
  calc
    _ ≤ ‖(s - r) • u‖ + ‖s • (v - u)‖ := norm_add_le _ _
    _ = (r - s) + s * ‖v - u‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
        abs_of_nonpos (sub_nonpos.mpr hsr), hu, mul_one, neg_sub]
    _ < r := by nlinarith [mul_lt_mul_of_pos_left huv hs]

end OMA.MaxwellBallCone

open scoped BigOperators

namespace OMA.MaxwellBallGroups

variable {E : Type*} [PseudoMetricSpace E]

/-- One direction/site fiber lies in an open ball centered at one of its
sample points and of radius strictly below the selected site distance. -/
theorem exists_ball_of_groups {K n : ℕ} (S : Finset E) (hS : S.Nonempty)
    (a : Fin n → E) (label : E → Fin K) (p : E → Fin n)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, label x = label y → p x = p y →
      dist y (a (p y)) ≤ dist x (a (p x)) → dist y x < dist x (a (p x))) :
    ∃ x ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ ρ < dist x (a (p x)) ∧
      S.card ≤ (K * n) * (S.filter (fun y => dist y x < ρ)).card := by
  classical
  let key (x : E) : Fin K × Fin n := (label x, p x)
  let bins : Finset (Fin K × Fin n) := Finset.univ
  let fiber (j : Fin K × Fin n) := S.filter (fun y => key y = j)
  have hSpos : 0 < S.card := Finset.card_pos.mpr hS
  obtain ⟨x₀, _⟩ := hS
  have hbins : bins.Nonempty := ⟨key x₀, Finset.mem_univ _⟩
  obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image bins (fun j => (fiber j).card) hbins
  have hcard : S.card ≤ (K * n) * (fiber j).card := by
    calc
      S.card = ∑ i ∈ bins, (fiber i).card :=
        Finset.card_eq_sum_card_fiberwise (f := key) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _i ∈ bins, (fiber j).card := Finset.sum_le_sum hjmax
      _ = (K * n) * (fiber j).card := by simp [bins]
  have hf : (fiber j).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, mul_zero] at hcard
    exact (not_le_of_gt hSpos) hcard
  let r (z : E) := dist z (a (p z))
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image (fiber j) r hf
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
  have hdist (y : E) (hy : y ∈ fiber j) : dist y x < r x := by
    have hy' := Finset.mem_filter.mp hy
    have hx' := Finset.mem_filter.mp hx
    have he : key x = key y := hx'.2.trans hy'.2.symm
    exact hpair x hxS y hy'.1 (congrArg Prod.fst he) (congrArg Prod.snd he) (hxmax y hy)
  obtain ⟨y₀, hy₀, hymax⟩ := Finset.exists_max_image (fiber j) (fun y => dist y x) hf
  have hlt := hdist y₀ hy₀
  have hnn : 0 ≤ dist y₀ x := dist_nonneg
  obtain ⟨ρ, hρ, hρr⟩ := exists_between hlt
  refine ⟨x, hxS, ρ, lt_of_le_of_lt hnn hρ, hρr, hcard.trans ?_⟩
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (hymax y hy).trans_lt hρ⟩


end OMA.MaxwellBallGroups

namespace OMA.MaxwellEmptyBall
open OMA.MaxwellBallCone

theorem nearest_labels {K n : ℕ} (hn : 0 < n) (hK : 0 < K)
    (c : Fin K → E) (hc : ∀ u : E, ‖u‖ = 1 → ∃ i, dist u (c i) < (1 : ℝ)/3)
    (a : Fin n → E) (S : Set E) (hS : S ⊆ (Set.range a)ᶜ) :
    ∃ (p : E → Fin n) (l : E → Fin K),
      (∀ x j, dist x (a (p x)) ≤ dist x (a j)) ∧
      (∀ x ∈ S, 0 < dist x (a (p x))) ∧
      ∀ x ∈ S, ∀ y ∈ S, p x = p y → l x = l y →
        dist y (a (p y)) ≤ dist x (a (p x)) → dist y x < dist x (a (p x)) := by
  classical
  have hN : Finset.univ.Nonempty (α := Fin n) := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hMin (x : E) : ∃ i, ∀ j, dist x (a i) ≤ dist x (a j) := by
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => dist x (a j)) hN
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose p hp using hMin
  have hpos (x : E) (hx : x ∈ S) : 0 < dist x (a (p x)) := by
    apply dist_pos.mpr
    intro he
    exact hS hx ⟨p x, he.symm⟩
  let l (x : E) : Fin K := if hx : x ∈ S then
    (hc _ (unitDirection_norm (hpos x hx))).choose else ⟨0, hK⟩
  have hcov (x : E) (hx : x ∈ S) : dist (unitDirection (a (p x)) x) (c (l x)) < 1/3 := by
    simpa only [l, dif_pos hx] using (hc _ (unitDirection_norm (hpos x hx))).choose_spec
  refine ⟨p, l, hp, hpos, ?_⟩
  intro x hx y hy hpy hly hrad
  have h1 := hcov x hx
  have h2 := hcov y hy
  rw [← hpy, ← hly] at h2
  rw [← hpy] at hrad
  have htriangle := dist_triangle (unitDirection (a (p x)) x) (c (l x))
    (unitDirection (a (p x)) y)
  rw [dist_comm (c (l x))] at htriangle
  have hypos := hpos y hy
  rw [← hpy] at hypos
  rw [dist_comm y x]
  exact dist_lt_of_close_directions (hpos x hx) hypos hrad (by linarith)

end OMA.MaxwellEmptyBall

open OMA.MaxwellBallCone OMA.MaxwellEmptyBall OMA.MaxwellBallGroups

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5.H1 := by
  classical
  obtain ⟨K, c, hK, hc⟩ := exists_cone_centers
  refine ⟨K, ?_⟩
  intro n hn a S hfin hne hS
  obtain ⟨p, l, hp, _, hpair⟩ := nearest_labels hn hK c hc a S hS
  let T := hfin.toFinset
  have hT (x : E) : x ∈ T ↔ x ∈ S := hfin.mem_toFinset
  have hneT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (hT x).mpr hx⟩
  obtain ⟨x, hx, r, hr, hclear, hcard⟩ := exists_ball_of_groups T hneT a l p (by
    intro x hx y hy hl he hd
    exact hpair x ((hT x).mp hx) y ((hT y).mp hy) he hl hd)
  refine ⟨x, r, (hT x).mp hx, hr, fun j => hclear.trans_le (hp x j), ?_⟩
  have hcoe : (↑(T.filter (fun y => dist y x < r)) : Set E) = S ∩ Metric.ball x r := by
    ext y
    simp [T, Metric.mem_ball]
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, hfin.encard_eq_coe_toFinset_card]
  exact_mod_cast hcard
