import FormalConjectures.ErdosProblems.«750»

/-!
Argument: take the shift graph on ordered pairs of distinct elements of an infinite type (the darts of
the complete graph on `ULift ℕ`, two darts being adjacent when one ends where the other starts).
A colouring with finitely many colours would make the map sending `a` to the set of colours of darts
starting at `a` injective into a finite type. For a finite set `S` of darts, the darts of `S` leaving a
vertex set `d` form an independent set; averaging over all `d` in the powerset of a finite `t` containing
all endpoints, some `d` is left by at least a quarter of `S`.

Reused from the incumbent proof: the shift graph, the finite palette injectivity argument for infinite
chromatic number, the directed cuts as independent sets, the endpoint set from the two images of `S`,
double counting over `t.powerset`, the count
`2 ^ (#t - 2)` of the sets separating a given pair, and the final estimate from `1 / 4 < c`.
New here: pairs of distinct elements via `Dart`/`DartAdj`/`fromRel` (no ordering, no trichotomy), the
separating sets bounded below by the interval `Icc {a} (t.erase b)`, a maximal cut combined with
`card_mul_le_card_mul`, and `t` enlarged by `Infinite.exists_superset_card_eq` to have two spare elements.
-/
open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos750.erdos_750.variants.c_gt_quarter := by
  classical
  refine fun c hc => ⟨_, fromRel (⊤ : SimpleGraph (ULift ℕ)).DartAdj, by_contra fun h =>
    let ⟨_, ⟨f⟩⟩ := chromaticNumber_ne_top_iff_exists.1 h
    not_injective_infinite_finite (fun a => f '' {v | v.fst = a}) fun a b h => by_contra fun n =>
      let ⟨v, e, j⟩ := h.le ⟨⟨(a, b), n⟩, rfl, rfl⟩
      absurd j (f.valid ⟨by grind, .inr e.symm⟩), ?_⟩
  rintro _ S hm rfl
  obtain ⟨S, rfl⟩ := (Set.finite_of_ncard_pos hm).exists_finset_coe
  let C (d : Finset _) := S.filter fun v => v.fst ∈ d ∧ v.snd ∉ d
  obtain ⟨t, ht, e⟩ := Infinite.exists_superset_card_eq (S.image (·.fst) ∪ S.image (·.snd)) _ (Nat.le_add_right _ 2)
  obtain ⟨d, -, h⟩ := exists_max_image _ (C · |>.card) ⟨_, mem_powerset_self t⟩
  have h := card_mul_le_card_mul _ (m := 2 ^ (#t - 2)) (fun v hv => by
    have : v.fst ∈ t ∧ v.snd ∈ t ∧ v.fst ≠ v.snd := by grind [v.adj.ne]
    exact .trans (by simp [*, card_Icc_finset]) (card_le_card (s := Icc {v.fst} (t.erase v.snd)) fun x => by simp +contextual [bipartiteAbove, subset_erase])) h
  rw [card_powerset, e, pow_add, mul_comm, mul_assoc] at h
  have h := Nat.le_of_mul_le_mul_left h (by simp)
  refine ⟨C d, by grind, fun u p v q _ j => by grind [fromRel_adj, DartAdj], ?_⟩
  rify at h hc
  simp [← NNReal.coe_le_coe]
  nlinarith
