import OMAStatements.S_mo_386884
import Mathlib

open Finset

private theorem common_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (huv : u ≠ v) :
    (G.incidenceFinset u ∩ G.incidenceFinset v).card = if G.Adj u v then 1 else 0 := by
  by_cases h : G.Adj u v
  · have heq : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u,v)} := by
      ext e
      simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.mem_singleton]
      have hs := G.incidenceSet_inter_incidenceSet_of_adj h
      exact Set.ext_iff.mp hs e
    simp [h, heq]
  · have heq : G.incidenceFinset u ∩ G.incidenceFinset v = ∅ := by
      ext e
      simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.notMem_empty, iff_false]
      exact fun hh => h (G.adj_of_mem_incidenceSet huv hh.1 hh.2)
    simp [h, heq]

private noncomputable def incident {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (e : Sym2 V) : ℝ :=
  if e ∈ G.incidenceFinset v then 1 else 0

private theorem incident_dist {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (huv : u ≠ v) :
    (∑ e : Sym2 V, (incident G u e - incident G v e)^2) =
      (G.degree u : ℝ) + G.degree v - 2 * (if G.Adj u v then 1 else 0) := by
  classical
  have hp (e : Sym2 V) : (incident G u e - incident G v e)^2 =
      incident G u e + incident G v e - 2 * (if e ∈ G.incidenceFinset u ∩ G.incidenceFinset v then (1:ℝ) else 0) := by
    by_cases hu : e ∈ G.incidenceFinset u <;> by_cases hv : e ∈ G.incidenceFinset v <;>
      norm_num [incident, hu, hv]
  simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcount (A : Finset (Sym2 V)) :
      (∑ e : Sym2 V, if e ∈ A then (1:ℝ) else 0) = A.card := by simp
  change (∑ e : Sym2 V, if e ∈ G.incidenceFinset u then (1:ℝ) else 0) +
    (∑ e : Sym2 V, if e ∈ G.incidenceFinset v then (1:ℝ) else 0) -
      2 * (∑ e : Sym2 V, if e ∈ G.incidenceFinset u ∩ G.incidenceFinset v then (1:ℝ) else 0) = _
  rw [hcount, hcount, hcount, G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree,
    common_edges G u v huv]
  split_ifs <;> norm_num

private noncomputable def privateCoord {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v x : V) : ℝ :=
  if x = v then Real.sqrt ((Fintype.card V : ℝ) + 1 - G.degree v) else 0

private theorem private_dist {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (huv : u ≠ v) :
    (∑ x : V, (privateCoord G u x - privateCoord G v x)^2) =
      ((Fintype.card V : ℝ) + 1 - G.degree u) + ((Fintype.card V : ℝ) + 1 - G.degree v) := by
  classical
  have hdu : (G.degree u : ℝ) ≤ Fintype.card V := by exact_mod_cast (G.degree_lt_card_verts u).le
  have hdv : (G.degree v : ℝ) ≤ Fintype.card V := by exact_mod_cast (G.degree_lt_card_verts v).le
  have hpu : 0 ≤ (Fintype.card V : ℝ) + 1 - G.degree u := by linarith
  have hpv : 0 ≤ (Fintype.card V : ℝ) + 1 - G.degree v := by linarith
  have point (x : V) : (privateCoord G u x - privateCoord G v x)^2 =
      (if x = u then ((Fintype.card V : ℝ) + 1 - G.degree u) else 0) +
      (if x = v then ((Fintype.card V : ℝ) + 1 - G.degree v) else 0) := by
    by_cases hu : x = u <;> by_cases hv : x = v <;>
      simp_all [privateCoord, Real.sq_sqrt hpu, Real.sq_sqrt hpv]
  simp_rw [point, Finset.sum_add_distrib]
  simp

private noncomputable def rawPoint {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : EuclideanSpace ℝ (Sym2 V ⊕ V) :=
  WithLp.toLp 2 (Sum.elim (incident G v) (privateCoord G v))

private theorem raw_dist {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (huv : u ≠ v) :
    dist (rawPoint G u) (rawPoint G v)^2 =
      2 * ((Fintype.card V : ℝ) + 1) - 2 * (if G.Adj u v then 1 else 0) := by
  classical
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type]
  simp only [rawPoint, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, Real.dist_eq, sq_abs]
  rw [incident_dist G u v huv, private_dist G u v huv]
  ring

private noncomputable def unitPoint {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : EuclideanSpace ℝ (Sym2 V ⊕ V) :=
  (1 / Real.sqrt (2 * Fintype.card V) : ℝ) • rawPoint G v

private theorem unit_dist {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (huv : u ≠ v) :
    (G.Adj u v ↔ dist (unitPoint G u) (unitPoint G v) = 1) ∧
      0 < dist (unitPoint G u) (unitPoint G v) := by
  classical
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hspos : 0 < Real.sqrt (2 * Fintype.card V : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hs : (Real.sqrt (2 * Fintype.card V : ℝ))^2 = 2 * Fintype.card V := Real.sq_sqrt (by positivity)
  have heq : dist (unitPoint G u) (unitPoint G v)^2 * (2 * Fintype.card V : ℝ) =
      2 * ((Fintype.card V : ℝ) + 1) - 2 * (if G.Adj u v then 1 else 0) := by
    rw [unitPoint, unitPoint, dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hr := raw_dist G u v huv
    field_simp
    nlinarith
  have hnonneg := dist_nonneg (x := unitPoint G u) (y := unitPoint G v)
  by_cases hadj : G.Adj u v
  · simp only [hadj, if_true] at heq
    have hfac : (2 * (Fintype.card V : ℝ)) *
        (dist (unitPoint G u) (unitPoint G v)^2 - 1) = 0 := by nlinarith
    have hd2 : dist (unitPoint G u) (unitPoint G v)^2 = 1 := by
      have hh := (mul_eq_zero.mp hfac).resolve_left (by positivity)
      linarith
    have hd : dist (unitPoint G u) (unitPoint G v) = 1 := by nlinarith
    exact ⟨by simp [hadj, hd], by linarith⟩
  · simp only [hadj, if_false] at heq
    have hd : dist (unitPoint G u) (unitPoint G v) ≠ 1 := by intro h; rw [h] at heq; nlinarith
    have hp : 0 < dist (unitPoint G u) (unitPoint G v) := by
      by_contra hn
      have hz : dist (unitPoint G u) (unitPoint G v) = 0 := by linarith
      rw [hz] at heq
      nlinarith
    exact ⟨by simp [hadj, hd], hp⟩

theorem OMA.solution : type_of% @OMA.S_mo_386884.main := by
  intro V _ G
  classical
  letI : Fintype V := Fintype.ofFinite V
  by_cases hV : Nonempty V
  · letI : Nonempty V := hV
    let ι := Sym2 V ⊕ V
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let Ψ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    refine ⟨Fintype.card ι, fun v => Ψ (unitPoint G v), ?_, ?_⟩
    · intro u v huv
      by_contra hne
      have hp := (unit_dist G u v hne).2
      have hzero : dist (unitPoint G u) (unitPoint G v) = 0 := by
        have he : unitPoint G u = unitPoint G v := Ψ.injective huv
        rw [he, dist_self]
      linarith
    · intro u v huv
      rw [LinearIsometryEquiv.dist_map]
      exact (unit_dist G u v huv).1
  · have hempty : IsEmpty V := not_nonempty_iff.mp hV
    letI : IsEmpty V := hempty
    refine ⟨0, fun v => isEmptyElim v, ?_, ?_⟩
    · intro u; exact isEmptyElim u
    · intro u; exact isEmptyElim u