import OMAStatements.S_mo_455501
import Mathlib

-- Problem: MathOverflow 455501 (spectral radius versus mean degree).
-- Part 1: Hong-type bound r^2 <= 2m - s + 1 by Cauchy-Schwarz on the eigen-equations and
-- a degree count over non-neighbours of active vertices; the second inequality follows by AM-GM.
-- Part 2: a star with isolated vertices. Part 4: explicit positive eigenvector (10, 5, 2).
-- Part 3: for p > q the box product K(c, c s^2) x K(A, A) with s = 2p, c = (p-q)(4p^2+1),
-- A = 2p(4p^2(q-1)+q) has spectral radius c s + A and mean degree 2cs^2/(s^2+1) + A, whose ratio
-- is p/q; for p = q the 4-cycle. A positive eigenvector certifies the top eigenvalue.

namespace M455
open OMA.S_mo_455501 Finset SimpleGraph

variable {V : Type} [Fintype V]

lemma mem_nb (G : SimpleGraph V) (v u : V) : u ∈ neighbors G v ↔ G.Adj v u := by
  classical
  unfold neighbors
  simp

lemma nb_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    neighbors G v = univ.filter (fun u => G.Adj v u) := by
  ext u; simp [mem_nb]

lemma mem_active (G : SimpleGraph V) (v : V) : v ∈ active G ↔ (neighbors G v).Nonempty := by
  classical
  unfold active
  simp

lemma sum_nb (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (f : V → ℝ) :
    ∑ u ∈ neighbors G v, f u = ∑ u, if G.Adj v u then f u else 0 := by
  rw [nb_eq, Finset.sum_filter]

/-- Every vertex: the degrees of its neighbours sum to at most `T - n' + 1`. -/
lemma nb_deg_bound (G : SimpleGraph V) (u : V) :
    (∑ v ∈ neighbors G u, ((neighbors G v).card : ℝ)) ≤
      (totalDegree G : ℝ) - (active G).card + 1 := by
  classical
  set T := totalDegree G
  have hT : (T : ℝ) = ∑ v, ((neighbors G v).card : ℝ) := by
    simp [T, totalDegree]
  -- active vertices have degree at least one
  have hact : ∀ v ∈ active G, 1 ≤ (neighbors G v).card := by
    intro v hv
    rw [mem_active] at hv
    exact hv.card_pos
  have hsub : neighbors G u ⊆ active G := by
    intro v hv
    rw [mem_active]
    exact ⟨u, (mem_nb G v u).2 ((mem_nb G u v).1 hv).symm⟩
  by_cases hu : u ∈ active G
  · set B := (active G) \ neighbors G u
    have huB : u ∈ B := by
      simp only [B, Finset.mem_sdiff, hu, true_and, mem_nb]
      exact G.loopless.irrefl u
    have hcardB : (B.card : ℝ) = (active G).card - (neighbors G u).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      push_cast [Finset.card_le_card hsub]
      ring
    have hdisj : Disjoint (neighbors G u) B := Finset.disjoint_sdiff
    have h1 : ∑ v ∈ neighbors G u, ((neighbors G v).card : ℝ) + ∑ v ∈ B, ((neighbors G v).card : ℝ)
        ≤ T := by
      rw [← Finset.sum_union hdisj, hT]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intros; positivity
    have h2 : ((B.card : ℝ) - 1) + (neighbors G u).card ≤ ∑ v ∈ B, ((neighbors G v).card : ℝ) := by
      rw [← Finset.add_sum_erase B _ huB]
      have : ((B.erase u).card : ℝ) ≤ ∑ v ∈ B.erase u, ((neighbors G v).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        apply Finset.sum_le_sum
        intro v hv
        have hvB : v ∈ B := Finset.mem_of_mem_erase hv
        have : v ∈ active G := (Finset.mem_sdiff.1 hvB).1
        exact_mod_cast hact v this
      rw [Finset.card_erase_of_mem huB] at this
      have hB1 : 1 ≤ B.card := Finset.card_pos.2 ⟨u, huB⟩
      push_cast [hB1] at this
      linarith
    linarith
  · have hempty : neighbors G u = ∅ := by
      rw [mem_active, Finset.not_nonempty_iff_eq_empty] at hu
      exact hu
    rw [hempty, Finset.sum_empty]
    have : ((active G).card : ℝ) ≤ T := by
      rw [hT, Finset.card_eq_sum_ones, Nat.cast_sum]
      calc ∑ v ∈ active G, ((1 : ℕ) : ℝ) ≤ ∑ v ∈ active G, ((neighbors G v).card : ℝ) := by
            apply Finset.sum_le_sum; intro v hv; exact_mod_cast hact v hv
        _ ≤ ∑ v, ((neighbors G v).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    linarith

lemma hong (G : SimpleGraph V) (r : ℝ) (he : eigenvalue G r) :
    r ^ 2 ≤ (totalDegree G : ℝ) - (active G).card + 1 := by
  classical
  obtain ⟨x, hx0, hx⟩ := he
  set K := (totalDegree G : ℝ) - (active G).card + 1
  have hS : 0 < ∑ v, x v ^ 2 := by
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
      by_contra h; push_neg at h; exact hx0 (funext h)
    have : 0 < x v ^ 2 := by positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ v))
  have step : r ^ 2 * ∑ v, x v ^ 2 ≤ K * ∑ v, x v ^ 2 := by
    calc r ^ 2 * ∑ v, x v ^ 2 = ∑ v, (∑ u ∈ neighbors G v, x u) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; rw [hx v]; ring
      _ ≤ ∑ v, ((neighbors G v).card : ℝ) * ∑ u ∈ neighbors G v, x u ^ 2 := by
          apply Finset.sum_le_sum; intro v _
          have := Finset.sum_mul_sq_le_sq_mul_sq (neighbors G v) (fun _ => (1 : ℝ)) x
          simpa using this
      _ = ∑ u, x u ^ 2 * ∑ v ∈ neighbors G u, ((neighbors G v).card : ℝ) := by
          simp_rw [sum_nb, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h : G.Adj v u
          · rw [if_pos h, if_pos h.symm]; ring
          · rw [if_neg h, if_neg (fun h' => h h'.symm)]; ring
      _ ≤ ∑ u, x u ^ 2 * K := by
          apply Finset.sum_le_sum; intro u _
          exact mul_le_mul_of_nonneg_left (nb_deg_bound G u) (sq_nonneg _)
      _ = K * ∑ v, x v ^ 2 := by rw [Finset.mul_sum]; simp [mul_comm]
  exact le_of_mul_le_mul_right step hS

lemma part1 (G : SimpleGraph V) (r : ℝ) (he : eigenvalue G r) (hne : (active G).Nonempty) :
    r^2+(active G).card ≤ (totalDegree G:ℝ)+1 ∧
      4*((active G).card-1:ℝ)*r^2 ≤ (totalDegree G:ℝ)^2 := by
  have h := hong G r he
  have h1 : (1 : ℝ) ≤ (active G).card := by exact_mod_cast hne.card_pos
  refine ⟨by linarith, ?_⟩
  have h2 : 0 ≤ ((active G).card - 1 : ℝ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ 4 * ((active G).card - 1)),
    sq_nonneg ((totalDegree G : ℝ) - 2 * ((active G).card - 1))]

end M455

namespace M455
open OMA.S_mo_455501 Finset SimpleGraph

variable {V : Type} [Fintype V]

/-- A positive eigenvector bounds every eigenvalue. -/
lemma perron [Nonempty V] (G : SimpleGraph V) (r : ℝ) (x : V → ℝ) (hpos : ∀ v, 0 < x v)
    (hx : ∀ v, ∑ u ∈ neighbors G v, x u = r * x v) : topEigen G r := by
  refine ⟨⟨x, fun h => ?_, hx⟩, ?_⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    have := hpos v; rw [h] at this; simp at this
  · rintro t ⟨y, hy0, hy⟩
    obtain ⟨w, hw⟩ : ∃ w, y w ≠ 0 := by
      by_contra h; push_neg at h; exact hy0 (funext h)
    obtain ⟨v0, -, hv0⟩ := Finset.exists_max_image univ (fun v => |y v| / x v) univ_nonempty
    set c := |y v0| / x v0
    have hle : ∀ u, |y u| ≤ c * x u := by
      intro u
      have := hv0 u (mem_univ u)
      rwa [div_le_iff₀ (hpos u)] at this
    have hc : 0 < c := by
      have h1 := hv0 w (mem_univ w)
      have : 0 < |y w| / x w := div_pos (abs_pos.2 hw) (hpos w)
      linarith
    have hyv0 : |y v0| = c * x v0 := by
      simp only [c]; field_simp [(hpos v0).ne']
    have hr : 0 ≤ r := by
      have hs : 0 ≤ ∑ u ∈ neighbors G v0, x u := Finset.sum_nonneg (fun u _ => (hpos u).le)
      rw [hx v0] at hs
      exact nonneg_of_mul_nonneg_left hs (hpos v0)
    have key : |t| * |y v0| ≤ r * |y v0| := by
      calc |t| * |y v0| = |∑ u ∈ neighbors G v0, y u| := by rw [hy v0, abs_mul]
        _ ≤ ∑ u ∈ neighbors G v0, |y u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ neighbors G v0, c * x u := Finset.sum_le_sum fun u _ => hle u
        _ = c * (r * x v0) := by rw [← Finset.mul_sum, hx v0]
        _ = r * |y v0| := by rw [hyv0]; ring
    have hpos0 : 0 < |y v0| := by rw [hyv0]; exact mul_pos hc (hpos v0)
    have := le_of_mul_le_mul_right key hpos0
    exact le_trans (le_abs_self t) this

/-- the pineapple graph -/
lemma pine_nb (v : Fin 20) :
    neighbors pineapple v = univ.filter (fun u => v ≠ u ∧ (v = 0 ∨ u = 0 ∨ v.val < 5 ∧ u.val < 5)) := by
  ext u; rw [mem_nb]; simp [pineapple]

lemma part4 : pineapple.Connected ∧ meanDegree pineapple = 5/2 ∧ topEigen pineapple 5 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∀ v : Fin 20, pineapple.Reachable 0 v := by
      intro v
      by_cases hv : v = 0
      · subst hv; rfl
      · exact SimpleGraph.Adj.reachable ⟨Ne.symm hv, Or.inl rfl⟩
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  · unfold meanDegree totalDegree
    simp_rw [pine_nb]
    have : (∑ v : Fin 20, (univ.filter (fun u : Fin 20 =>
        v ≠ u ∧ (v = 0 ∨ u = 0 ∨ v.val < 5 ∧ u.val < 5))).card) = 50 := by decide
    rw [this]; norm_num
  · let f : Fin 20 → ℕ := fun v => if v = 0 then 10 else if v.val < 5 then 5 else 2
    apply perron pineapple 5 (fun v => (f v : ℝ))
    · intro v; simp only [f]; split_ifs <;> norm_num
    · intro v
      rw [pine_nb]
      have key : ∀ v : Fin 20, (∑ u ∈ univ.filter (fun u : Fin 20 =>
          v ≠ u ∧ (v = 0 ∨ u = 0 ∨ v.val < 5 ∧ u.val < 5)), f u) = 5 * f v := by decide
      have := congrArg (fun n : ℕ => (n : ℝ)) (key v)
      push_cast at this
      exact this

end M455

namespace M455
open OMA.S_mo_455501 Finset SimpleGraph

/-- star with `r` leaves plus `z` isolated vertices -/
def starG (r z : ℕ) : SimpleGraph (Option (Fin r) ⊕ Fin z) :=
  SimpleGraph.fromRel (fun a b => a = Sum.inl none ∧ ∃ i, b = Sum.inl (some i))

lemma starG_adj (r z : ℕ) (a b : Option (Fin r) ⊕ Fin z) :
    (starG r z).Adj a b ↔
      (a = Sum.inl none ∧ ∃ i, b = Sum.inl (some i)) ∨ (b = Sum.inl none ∧ ∃ i, a = Sum.inl (some i)) := by
  simp only [starG, fromRel_adj]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨rfl, i, h⟩ | ⟨rfl, i, h⟩ <;> simp at h

lemma starG_sum (r z : ℕ) (v : Option (Fin r) ⊕ Fin z) (f : Option (Fin r) ⊕ Fin z → ℝ) :
    ∑ u ∈ neighbors (starG r z) v, f u =
      match v with
      | Sum.inl none => ∑ i : Fin r, f (Sum.inl (some i))
      | Sum.inl (some _) => f (Sum.inl none)
      | Sum.inr _ => 0 := by
  classical
  rw [sum_nb, Fintype.sum_sum_type, Fintype.sum_option]
  rcases v with (_ | i) | k
  · simp [starG_adj]
  · simp [starG_adj]
  · simp [starG_adj]

lemma starG_card (r z : ℕ) (v : Option (Fin r) ⊕ Fin z) :
    ((neighbors (starG r z) v).card : ℝ) =
      match v with
      | Sum.inl none => (r : ℝ)
      | Sum.inl (some _) => 1
      | Sum.inr _ => 0 := by
  have := starG_sum r z v (fun _ => 1)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  rw [this]
  rcases v with (_ | i) | k <;> simp

lemma starG_active (r z : ℕ) (hr : 0 < r) :
    active (starG r z) = univ.filter (fun v : Option (Fin r) ⊕ Fin z => v.isLeft) := by
  ext v
  rw [mem_active, ← Finset.card_pos]
  have h := starG_card r z v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases v with (_ | i) | k
  · have h' : (neighbors (starG r z) (Sum.inl none)).card = r := by exact_mod_cast (by simpa using h)
    simp [h', hr]
  · have h' : (neighbors (starG r z) (Sum.inl (some i))).card = 1 := by exact_mod_cast (by simpa using h)
    simp [h']
  · have h' : (neighbors (starG r z) (Sum.inr k)).card = 0 := by exact_mod_cast (by simpa using h)
    simp [h']

lemma starG_active_card (r z : ℕ) (hr : 0 < r) : (active (starG r z)).card = r + 1 := by
  rw [starG_active r z hr, Finset.card_filter, Fintype.sum_sum_type]
  simp

lemma starG_total (r z : ℕ) : (totalDegree (starG r z) : ℝ) = 2 * r := by
  unfold totalDegree
  push_cast
  simp_rw [starG_card]
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp; ring

lemma part2 (r z : ℕ) (hr : 0 < r) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = r+1+z ∧ (active G).card=r+1 ∧ totalDegree G=2*r ∧
      topEigen G (Real.sqrt r) := by
  refine ⟨Option (Fin r) ⊕ Fin z, inferInstance, starG r z, by simp, starG_active_card r z hr, ?_, ?_⟩
  · have := starG_total r z
    exact_mod_cast this
  · constructor
    · refine ⟨fun v => match v with
        | Sum.inl none => Real.sqrt r
        | Sum.inl (some _) => 1
        | Sum.inr _ => 0, ?_, ?_⟩
      · intro h
        have := congrFun h (Sum.inl none)
        simp at this <;> omega
      · intro v
        rw [starG_sum]
        rcases v with (_ | i) | k
        · simp
        · simp
        · simp
    · intro t ht
      have h := hong (starG r z) t ht
      rw [starG_total, starG_active_card r z hr] at h
      push_cast at h
      have : t ^ 2 ≤ r := by linarith
      calc t ≤ |t| := le_abs_self t
        _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
        _ ≤ Real.sqrt r := Real.sqrt_le_sqrt this

end M455

namespace M455
open OMA.S_mo_455501 Finset SimpleGraph

abbrev KB (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) := completeBipartiteGraph (Fin a) (Fin b)

lemma kb_sum (a b : ℕ) (v : Fin a ⊕ Fin b) (f : Fin a ⊕ Fin b → ℝ) [DecidableRel (KB a b).Adj] :
    (∑ u, if (KB a b).Adj v u then f u else 0) =
      match v with
      | Sum.inl _ => ∑ j : Fin b, f (Sum.inr j)
      | Sum.inr _ => ∑ i : Fin a, f (Sum.inl i) := by
  rw [Fintype.sum_sum_type]
  rcases v with i | j <;> simp [KB]

lemma kb_connected (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (KB a b).Connected := by
  have h0 : ∀ v, (KB a b).Reachable (Sum.inl ⟨0, ha⟩) v := by
    have e : (KB a b).Adj (Sum.inl ⟨0, ha⟩) (Sum.inr ⟨0, hb⟩) := by simp [KB]
    rintro (i | j)
    · have e2 : (KB a b).Adj (Sum.inr ⟨0, hb⟩) (Sum.inl i) := by simp [KB]
      exact e.reachable.trans e2.reachable
    · have e2 : (KB a b).Adj (Sum.inl ⟨0, ha⟩) (Sum.inr j) := by simp [KB]
      exact e2.reachable
  haveI : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, ha⟩⟩
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

abbrev PG (c s A : ℕ) : SimpleGraph ((Fin c ⊕ Fin (c * s ^ 2)) × (Fin A ⊕ Fin A)) :=
  KB c (c * s ^ 2) □ KB A A

lemma pg_sum (c s A : ℕ) (v : (Fin c ⊕ Fin (c * s ^ 2)) × (Fin A ⊕ Fin A))
    (f : (Fin c ⊕ Fin (c * s ^ 2)) × (Fin A ⊕ Fin A) → ℝ) :
    ∑ u ∈ neighbors (PG c s A) v, f u =
      (match v.1 with
        | Sum.inl _ => ∑ j : Fin (c * s ^ 2), f (Sum.inr j, v.2)
        | Sum.inr _ => ∑ i : Fin c, f (Sum.inl i, v.2)) +
      (match v.2 with
        | Sum.inl _ => ∑ j : Fin A, f (v.1, Sum.inr j)
        | Sum.inr _ => ∑ i : Fin A, f (v.1, Sum.inl i)) := by
  classical
  rw [sum_nb, Fintype.sum_prod_type]
  have hsplit : ∀ u1 u2, (if (PG c s A).Adj v (u1, u2) then f (u1, u2) else 0) =
      (if (KB c (c * s ^ 2)).Adj v.1 u1 ∧ v.2 = u2 then f (u1, u2) else 0) +
      (if (KB A A).Adj v.2 u2 ∧ v.1 = u1 then f (u1, u2) else 0) := by
    intro u1 u2
    by_cases h1 : (KB c (c * s ^ 2)).Adj v.1 u1 ∧ v.2 = u2
    · have : ¬ ((KB A A).Adj v.2 u2 ∧ v.1 = u1) := by
        rintro ⟨_, h⟩; exact (KB c (c * s ^ 2)).loopless.irrefl _ (h ▸ h1.1)
      rw [if_pos (boxProd_adj.2 (Or.inl h1)), if_pos h1, if_neg this, add_zero]
    · by_cases h2 : (KB A A).Adj v.2 u2 ∧ v.1 = u1
      · rw [if_pos (boxProd_adj.2 (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
      · have : ¬ (PG c s A).Adj v (u1, u2) := by
          intro h; rcases boxProd_adj.1 h with h | h
          · exact h1 h
          · exact h2 h
        rw [if_neg this, if_neg h1, if_neg h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · have : ∀ u1, (∑ u2, if (KB c (c * s ^ 2)).Adj v.1 u1 ∧ v.2 = u2 then f (u1, u2) else 0) =
        if (KB c (c * s ^ 2)).Adj v.1 u1 then f (u1, v.2) else 0 := by
      intro u1
      by_cases h : (KB c (c * s ^ 2)).Adj v.1 u1
      · simp only [h, true_and, if_true]
        rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]
      · simp only [h, false_and, if_false, Finset.sum_const_zero]
    simp_rw [this]
    rw [kb_sum c (c * s ^ 2) v.1 (fun u1 => f (u1, v.2))]
    rcases v with ⟨_ | _, _⟩ <;> rfl
  · rw [Finset.sum_comm]
    have : ∀ u2, (∑ u1, if (KB A A).Adj v.2 u2 ∧ v.1 = u1 then f (u1, u2) else 0) =
        if (KB A A).Adj v.2 u2 then f (v.1, u2) else 0 := by
      intro u2
      by_cases h : (KB A A).Adj v.2 u2
      · simp only [h, true_and, if_true]
        rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]
      · simp only [h, false_and, if_false, Finset.sum_const_zero]
    simp_rw [this]
    rw [kb_sum A A v.2 (fun u2 => f (v.1, u2))]
    rcases v with ⟨_, _ | _⟩ <;> rfl

end M455

namespace M455
open OMA.S_mo_455501 Finset SimpleGraph

lemma pg_card (c s A : ℕ) (v : (Fin c ⊕ Fin (c * s ^ 2)) × (Fin A ⊕ Fin A)) :
    ((neighbors (PG c s A) v).card : ℝ) =
      (match v.1 with | Sum.inl _ => ((c * s ^ 2 : ℕ) : ℝ) | Sum.inr _ => (c : ℝ)) + A := by
  have := pg_sum c s A v (fun _ => 1)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  rw [this]
  rcases v with ⟨_ | _, _ | _⟩ <;> simp

lemma pg_props (c s A : ℕ) (hc : 0 < c) (hs : 0 < s) (hA : 0 < A) :
    (PG c s A).Connected ∧ (PG c s A).IsBipartite ∧
    topEigen (PG c s A) ((c : ℝ) * s + A) ∧
    meanDegree (PG c s A) =
      ((c : ℝ) * (2 * A) * (c * s ^ 2 + A) + c * s ^ 2 * (2 * A) * (c + A)) /
        ((c + c * s ^ 2) * (2 * A)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (kb_connected c (c * s ^ 2) hc (by positivity)).boxProd (kb_connected A A hA hA)
  · let col : (Fin c ⊕ Fin (c * s ^ 2)) × (Fin A ⊕ Fin A) → Bool :=
      fun v => xor v.1.isLeft v.2.isLeft
    have hcol : ∀ {v w}, (PG c s A).Adj v w → col v ≠ col w := by
      rintro ⟨v1, v2⟩ ⟨w1, w2⟩ h
      rcases boxProd_adj.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2; subst h2
        simp only [col]
        rcases v1 with _ | _ <;> rcases w1 with _ | _ <;> rcases v2 with _ | _ <;> simp [KB] at h1 ⊢
      · simp only at h1 h2; subst h2
        simp only [col]
        rcases v2 with _ | _ <;> rcases w2 with _ | _ <;> rcases v1 with _ | _ <;> simp [KB] at h1 ⊢
    have := (SimpleGraph.Coloring.mk col hcol).colorable
    simpa using this
  · haveI : Nonempty ((Fin c ⊕ Fin (c * s ^ 2)) × (Fin A ⊕ Fin A)) :=
      ⟨(Sum.inl ⟨0, hc⟩, Sum.inl ⟨0, hA⟩)⟩
    let g : (Fin c ⊕ Fin (c * s ^ 2)) × (Fin A ⊕ Fin A) → ℝ :=
      fun v => match v.1 with | Sum.inl _ => (s : ℝ) | Sum.inr _ => 1
    apply perron (PG c s A) _ g
    · rintro ⟨_ | _, _⟩ <;> simp [g, hs]
    · intro v
      rw [pg_sum]
      rcases v with ⟨_ | _, _ | _⟩ <;> simp [g] <;> ring
  · unfold meanDegree totalDegree
    push_cast
    simp_rw [pg_card]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp [Fintype.sum_sum_type]
    ring

end M455

namespace M455
open OMA.S_mo_455501 Finset SimpleGraph

lemma part3 (p q : ℕ) (hq : 0 < q) (hpq : q ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (r : ℝ),
      G.Connected ∧ G.IsBipartite ∧ 0 < meanDegree G ∧ topEigen G r ∧ q*r=p*meanDegree G := by
  rcases eq_or_lt_of_le hpq with h | h
  · subst h
    obtain ⟨h1, h2, h3, h4⟩ := pg_props 1 1 1 one_pos one_pos one_pos
    refine ⟨_, inferInstance, PG 1 1 1, _, h1, h2, ?_, h3, ?_⟩
    · rw [h4]; norm_num
    · rw [h4]; norm_num
  · set s := 2 * p
    set c := (p - q) * (4 * p ^ 2 + 1)
    set A := 2 * p * (4 * p ^ 2 * (q - 1) + q)
    have hp : 0 < p := lt_of_lt_of_le hq hpq
    have hc : 0 < c := Nat.mul_pos (Nat.sub_pos_of_lt h) (by positivity)
    have hs : 0 < s := by positivity
    have hA : 0 < A := Nat.mul_pos (by positivity) (by positivity)
    obtain ⟨h1, h2, h3, h4⟩ := pg_props c s A hc hs hA
    refine ⟨_, inferInstance, PG c s A, _, h1, h2, ?_, h3, ?_⟩
    · rw [h4]; positivity
    · rw [h4]
      have ec : (c : ℝ) = ((p : ℝ) - q) * (4 * (p : ℝ) ^ 2 + 1) := by
        simp only [c]; push_cast [Nat.cast_sub hpq]; ring
      have eA : (A : ℝ) = 2 * p * (4 * (p : ℝ) ^ 2 * ((q : ℝ) - 1) + q) := by
        simp only [A]; push_cast [Nat.cast_sub hq]; ring
      have es : (s : ℝ) = 2 * p := by simp only [s]; push_cast; ring
      have hden : ((c : ℝ) + c * s ^ 2) * (2 * A) ≠ 0 := by positivity
      rw [mul_div_assoc', eq_div_iff hden, ec, eA, es]
      ring

end M455

open M455 in
theorem OMA.solution : type_of% @OMA.S_mo_455501.main :=
  ⟨fun V _ G r he hne => part1 G r he hne, fun r z hr => part2 r z hr,
    fun p q hq hpq => part3 p q hq hpq, part4⟩
