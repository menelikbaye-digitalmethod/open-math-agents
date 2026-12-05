import OMAReductions.R_Green14_W_3_19_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Single-point extensions of extremal red sets on 348 sites

This refinement of the central interval argument in PR 2262 is by @er3s56.
The underlying value was computed by Ahmed, Kullmann, and Snevily
(arXiv:1102.5433, §3.1).

The parent step has a red site within distance two of the center of a
349-site interval. The two endpoint tests use the prefix indexed from 0 to 347.

For a blue extension, enlarge the red set until every additional red site
would form a triple. A blue 18-term progression in this larger red coloring
is still blue in the original coloring. A finite weighted count settles every
case with at most five red sites on the incoming progressions. The six-site
threshold for those rows alone is sharp. At every scale, the six red offsets
17, 20, 22, 29, 31, 34 force the 18 offsets 0, 3, ..., 51 blue, so any such
copy aligned with the endpoint is settled as well. Apply the test in both orientations.
If both endpoints are red, the midpoint is blue, settling the center-red case.

For a red extension, delete redundant red sites while retaining 0 and the
prescribed red site just left of the center. Each other remaining red site
is then the unique red point of some 19-term progression. It suffices to
find a red pair in this smaller set whose third term is the new endpoint.
If such a pair is absent, adjoining 348 and taking the union with its reflection
gives a symmetric red set hitting every 19-term progression. The symmetric test
produces a triple in this union. It uses a point exclusive to each orientation,
so only prefixes exhibiting such a mixed triple remain in the red endpoint test.
-/

namespace OMA.R_Green14_W_3_19_R1_H1_R1

/-- A maximal red triple-free transversal must leave one incoming 18-term row blue. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.range 348 →
    (∃ c ∈ S, 172 ≤ c ∧ c ≤ 176) →
    (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∉ S) →
    (∀ a d : ℕ, 0 < d → a + 18 * d < 348 → ∃ t : Fin 19, a + t.val * d ∈ S) →
    (∀ x : ℕ, x < 348 → x ∉ S → ∃ a d : ℕ, 0 < d ∧
      a ∈ insert x S ∧ a + d ∈ insert x S ∧ a + 2 * d ∈ insert x S) →
    6 ≤ (S.filter (fun x => ∃ d : Fin 19, 0 < 348 - x ∧
      348 - x ≤ 18 * (d.val + 1) ∧ (d.val + 1) ∣ (348 - x))).card →
    (∀ a h : ℕ, 0 < h → a + 54 * h = 348 →
      ¬ (∀ u ∈ ([17, 20, 22, 29, 31, 34] : List ℕ), a + u * h ∈ S)) →
    ∃ a d : ℕ, 0 < d ∧ a + 18 * d = 348 ∧ ∀ t : Fin 18, a + t.val * d ∉ S

/-- The red endpoint test restricted to minimal transversals with a mixed reflected triple. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ S : Finset ℕ, S ⊆ Finset.range 348 →
    0 ∈ S → 174 - j ∈ S →
    (∀ x ∈ S, 174 - j < x → x < 174 + j → False) →
    (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∉ S) →
    (∀ a d : ℕ, 0 < d → a + 18 * d < 348 → ∃ t : Fin 19, a + t.val * d ∈ S) →
    (∀ x ∈ S, x ≠ 0 → x ≠ 174 - j → ∃ a d : ℕ, 0 < d ∧ a + 18 * d < 348 ∧
      (∃ t : Fin 19, a + t.val * d = x) ∧
      ∀ t : Fin 19, a + t.val * d ∈ S → a + t.val * d = x) →
    (let R (x : ℕ) := x = 348 ∨ x ∈ S
     ∃ a d : ℕ, 0 < d ∧ a + 2*d ≤ 348 ∧
       (R a ∨ R (348-a)) ∧ (R (a+d) ∨ R (348-(a+d))) ∧
       (R (a+2*d) ∨ R (348-(a+2*d))) ∧
       ¬ (R a ∧ R (a+d) ∧ R (a+2*d)) ∧
       ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d)))) →
    ∃ a d : ℕ, 0 < d ∧ a + 2 * d = 348 ∧ a ∈ S ∧ a + d ∈ S

/-- The reflection-symmetric transversal test on the whole interval. -/
def H3 : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ R : ℕ → Prop,
    (∀ x ≤ 348, R x ↔ R (348-x)) → R 348 → R (174-j) →
    (∀ x : ℕ, 174-j < x → x < 174+j → ¬ R x) →
    (∀ a d : ℕ, 0 < d → a+18*d ≤ 348 → ∃ t : Fin 19, R (a+t.val*d)) →
    ∃ a d : ℕ, 0 < d ∧ a+2*d ≤ 348 ∧ R a ∧ R (a+d) ∧ R (a+2*d)

lemma triple_in_reflected_union (test : H3) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 2)
    (R : ℕ → Prop) (endpoint : R 348) (anchor : R (174-j))
    (gap : ∀ x : ℕ, 174-j < x → x < 174+j → ¬ R x)
    (hit : ∀ a d : ℕ, 0 < d → a+18*d ≤ 348 → ∃ t : Fin 19, R (a+t.val*d))
    (free : ∀ a d : ℕ, 0 < d → a+2*d ≤ 348 → R a → R (a+d) → ¬ R (a+2*d)) :
    ∃ a d : ℕ, 0 < d ∧ a+2*d ≤ 348 ∧
      (R a ∨ R (348-a)) ∧ (R (a+d) ∨ R (348-(a+d))) ∧
      (R (a+2*d) ∨ R (348-(a+2*d))) ∧
      ¬ (R a ∧ R (a+d) ∧ R (a+2*d)) ∧
      ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d))) := by
  let U (x : ℕ) := R x ∨ R (348-x)
  have refl (x : ℕ) (hx : x ≤ 348) : U x ↔ U (348-x) := by
    simp only [U, show 348-(348-x) = x from by omega]
    exact or_comm
  have blank (x : ℕ) (lo : 174-j < x) (hi : x < 174+j) : ¬ U x :=
    fun h => h.elim (gap x lo hi) (gap (348-x) (by omega) (by omega))
  have covers (a d : ℕ) (hd : 0 < d) (he : a+18*d ≤ 348) :
      ∃ t : Fin 19, U (a+t.val*d) := by
    obtain ⟨t, ht⟩ := hit a d hd he
    exact ⟨t, Or.inl ht⟩
  obtain ⟨a, d, hd, he, h0, h1, h2⟩ := test j hj.1 hj.2 U refl
    (Or.inl endpoint) (Or.inl anchor) blank covers
  refine ⟨a, d, hd, he, h0, h1, h2, fun h => free a d hd he h.1 h.2.1 h.2.2, ?_⟩
  intro ⟨last, middle, first⟩
  let b := 348-(a+2*d)
  have hm : b+d = 348-(a+d) := by dsimp [b]; omega
  have hl : b+2*d = 348-a := by dsimp [b]; omega
  exact free b d hd (by omega) first (by rwa [hm]) (by rwa [hl])

lemma maximal_extension (S board : Finset ℕ) (hS : S ⊆ board)
    (hfree : ∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∉ S) :
    ∃ M : Finset ℕ, S ⊆ M ∧ M ⊆ board ∧
      (∀ a d : ℕ, 0 < d → a ∈ M → a + d ∈ M → a + 2 * d ∉ M) ∧
      ∀ x ∈ board, x ∉ M → ∃ a d : ℕ, 0 < d ∧
        a ∈ insert x M ∧ a + d ∈ insert x M ∧ a + 2 * d ∈ insert x M := by
  classical
  let free (U : Finset ℕ) := ∀ a d : ℕ, 0 < d → a ∈ U → a + d ∈ U → a + 2 * d ∉ U
  let family := board.powerset.filter (fun U => S ⊆ U ∧ free U)
  have mem (U : Finset ℕ) : U ∈ family ↔ U ⊆ board ∧ S ⊆ U ∧ free U := by
    simp only [family, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨M, hM, largest⟩ := family.exists_max_image Finset.card
    ⟨S, (mem S).mpr ⟨hS, fun _ hx => hx, hfree⟩⟩
  obtain ⟨bound, incl, good⟩ := (mem M).mp hM
  refine ⟨M, incl, bound, good, ?_⟩
  intro x hx hnew
  by_contra! still
  have member : insert x M ∈ family := (mem _).mpr
    ⟨Finset.insert_subset hx bound,
     fun _ hy => Finset.mem_insert_of_mem (incl hy), still⟩
  have card_bound := largest _ member
  rw [Finset.card_insert_of_notMem hnew] at card_bound
  omega

lemma minimal_transversal (S : Finset ℕ) (c : ℕ) (h0 : 0 ∈ S) (hc : c ∈ S)
    (hcover : ∀ a d : ℕ, 0 < d → a + 18 * d < 348 → ∃ t : Fin 19, a + t.val * d ∈ S) :
    ∃ M : Finset ℕ, M ⊆ S ∧ 0 ∈ M ∧ c ∈ M ∧
      (∀ a d : ℕ, 0 < d → a + 18 * d < 348 → ∃ t : Fin 19, a + t.val * d ∈ M) ∧
      ∀ x ∈ M, x ≠ 0 → x ≠ c → ∃ a d : ℕ, 0 < d ∧ a + 18 * d < 348 ∧
        (∃ t : Fin 19, a + t.val * d = x) ∧
        ∀ t : Fin 19, a + t.val * d ∈ M → a + t.val * d = x := by
  classical
  let covers (U : Finset ℕ) := ∀ a d : ℕ, 0 < d → a + 18 * d < 348 →
    ∃ t : Fin 19, a + t.val * d ∈ U
  let family := S.powerset.filter (fun U => 0 ∈ U ∧ c ∈ U ∧ covers U)
  have mem (U : Finset ℕ) : U ∈ family ↔ U ⊆ S ∧ 0 ∈ U ∧ c ∈ U ∧ covers U := by
    simp only [family, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨M, hM, smallest⟩ := family.exists_min_image Finset.card
    ⟨S, (mem S).mpr ⟨fun _ hx => hx, h0, hc, hcover⟩⟩
  obtain ⟨incl, hz, hcenter, hits⟩ := (mem M).mp hM
  refine ⟨M, incl, hz, hcenter, hits, ?_⟩
  intro x hx hx0 hxc
  have fails : ¬ covers (M.erase x) := by
    intro still
    have member : M.erase x ∈ family := (mem _).mpr
      ⟨fun _ hy => incl (Finset.mem_of_mem_erase hy),
       Finset.mem_erase.mpr ⟨Ne.symm hx0, hz⟩, Finset.mem_erase.mpr ⟨Ne.symm hxc, hcenter⟩, still⟩
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem hx)) (smallest _ member)
  dsimp only [covers] at fails
  push Not at fails
  obtain ⟨a, d, hd, hend, empty⟩ := fails
  have unique (t : Fin 19) (ht : a + t.val * d ∈ M) : a + t.val * d = x := by
    by_contra ne
    exact empty t (Finset.mem_erase.mpr ⟨ne, ht⟩)
  obtain ⟨t, ht⟩ := hits a d hd hend
  exact ⟨a, d, hd, hend, ⟨t, unique t ht⟩, unique⟩

set_option maxRecDepth 4000 in
/-- The 19 possible incoming rows have weight 33 and one site covers weight at most six. -/
lemma row_weights : ∃ W : Fin 19 → ℕ, (∑ d : Fin 19, W d) = 33 ∧
    ∀ y : Fin 349, (∑ d : Fin 19, if 0 < y.val ∧ y.val ≤ 18 * (d.val + 1) ∧
      (d.val + 1) ∣ y.val then W d else 0) ≤ 6 := by
  refine ⟨fun d => ([2, 0, 2, 0, 0, 0, 3, 0, 2, 2, 3, 2, 3, 1, 2, 2, 3, 0, 6] : List ℕ).getD d.val 0, ?_⟩
  decide

lemma six_predecessors (S : Finset ℕ) (hits : ∀ d : Fin 19, ∃ x ∈ S, 0 < 348 - x ∧
    348 - x ≤ 18 * (d.val + 1) ∧ (d.val + 1) ∣ (348 - x)) :
    6 ≤ (S.filter (fun x => ∃ d : Fin 19, 0 < 348 - x ∧
      348 - x ≤ 18 * (d.val + 1) ∧ (d.val + 1) ∣ (348 - x))).card := by
  obtain ⟨W, total, cap⟩ := row_weights
  let touches (d : Fin 19) (x : ℕ) := 0 < 348 - x ∧
    348 - x ≤ 18 * (d.val + 1) ∧ (d.val + 1) ∣ (348 - x)
  let U := S.filter (fun x => ∃ d : Fin 19, touches d x)
  have one_row (d : Fin 19) : W d ≤ ∑ x ∈ U, (if touches d x then W d else 0) := by
    obtain ⟨x, hx, ht⟩ := hits d
    have member : x ∈ U := Finset.mem_filter.mpr ⟨hx, d, ht⟩
    calc
      W d = (if touches d x then W d else 0) := (if_pos ht).symm
      _ ≤ ∑ y ∈ U, (if touches d y then W d else 0) :=
        Finset.single_le_sum (f := fun y => if touches d y then W d else 0)
          (fun y _ => Nat.zero_le _) member
  have count : 33 ≤ U.card * 6 := calc
    33 = ∑ d : Fin 19, W d := total.symm
    _ ≤ ∑ d : Fin 19, ∑ x ∈ U, (if touches d x then W d else 0) :=
      Finset.sum_le_sum (fun d _ => one_row d)
    _ = ∑ x ∈ U, ∑ d : Fin 19, (if touches d x then W d else 0) := Finset.sum_comm
    _ ≤ ∑ _x ∈ U, 6 := Finset.sum_le_sum (fun x _ => cap ⟨348 - x, by omega⟩)
    _ = U.card * 6 := by simp
  change 6 ≤ U.card
  omega

/-- These six distances from 348 meet all incoming rows and contain no red triple. -/
lemma six_distances_attain :
    ∃ D : Finset ℕ, D.card = 6 ∧
      (∀ d : Fin 19, ∃ y ∈ D, 0 < y ∧ y ≤ 18 * (d.val + 1) ∧ (d.val + 1) ∣ y) ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x < y → x + z ≠ 2 * y) := by
  refine ⟨{12, 13, 19, 90, 112, 187}, ?_⟩
  decide

/-- Six red sites force a whole 18-term row outside any set free of red triples. -/
lemma six_red_force_blue (S : Finset ℕ) (a h : ℕ) (hh : 0 < h)
    (free : ∀ p d : ℕ, 0 < d → p ∈ S → p + d ∈ S → p + 2 * d ∉ S)
    (red : ∀ u ∈ ([17, 20, 22, 29, 31, 34] : List ℕ), a + u * h ∈ S) :
    ∀ t : Fin 18, a + t.val * (3 * h) ∉ S := by
  let triple (t : Fin 18) : ℕ × ℕ :=
    ([(0, 17), (3, 14), (6, 14), (9, 11), (12, 5), (15, 7),
      (18, 2), (20, 1), (20, 2), (17, 5), (29, 1), (29, 2),
      (22, 7), (29, 5), (20, 11), (17, 14), (20, 14), (17, 17)] :
      List (ℕ × ℕ)).getD t.val (0, 0)
  have cert : ∀ t : Fin 18, 0 < (triple t).2 ∧ ∀ j : Fin 3,
      (triple t).1 + j.val * (triple t).2 ∈ ([17, 20, 22, 29, 31, 34] : List ℕ) ∨
      (triple t).1 + j.val * (triple t).2 = t.val * 3 := by
    dsimp only [triple]
    decide
  intro t ht
  obtain ⟨hd, cover⟩ := cert t
  have member (j : Fin 3) : a + ((triple t).1 + j.val * (triple t).2) * h ∈ S := by
    rcases cover j with prescribed | target
    · exact red _ prescribed
    · rw [target, Nat.mul_assoc]
      exact ht
  apply free (a + (triple t).1 * h) ((triple t).2 * h) (Nat.mul_pos hd hh)
  · simpa using member 0
  · simpa [Nat.add_mul, Nat.add_assoc] using member 1
  · simpa [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using member 2

lemma prefix_data (w : ℕ → Bool)
    (free : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      w a = true → w (a + d) = true → w (a + 2 * d) ≠ true)
    (hit : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 → ∃ t : Fin 19, w (a + t.val * d) = true) :
    ∃ S : Finset ℕ, (∀ i : ℕ, i ∈ S ↔ i < 348 ∧ w i = true) ∧
      (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∉ S) ∧
      (∀ a d : ℕ, 0 < d → a + 18 * d < 348 → ∃ t : Fin 19, a + t.val * d ∈ S) := by
  let S := (Finset.range 348).filter (fun x => w x = true)
  have mem (i : ℕ) : i ∈ S ↔ i < 348 ∧ w i = true := by simp [S]
  refine ⟨S, mem, ?_, ?_⟩
  · intro a d hd ha hb hc
    obtain ⟨hend, hred⟩ := (mem _).mp hc
    exact free a d hd (by omega) ((mem _).mp ha).2 ((mem _).mp hb).2 hred
  · intro a d hd hend
    obtain ⟨t, ht⟩ := hit a d hd (by omega)
    have hmul := Nat.mul_le_mul_right d (show t.val ≤ 18 from by omega)
    exact ⟨t, (mem _).mpr ⟨by omega, ht⟩⟩

lemma right_endpoint (test : H1) (w : ℕ → Bool)
    (free : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      w a = true → w (a + d) = true → w (a + 2 * d) ≠ true)
    (hit : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 → ∃ t : Fin 19, w (a + t.val * d) = true)
    (center : ∃ c : ℕ, 172 ≤ c ∧ c ≤ 176 ∧ w c = true) : w 348 = true := by
  obtain ⟨S, mem, hfree, hhit⟩ := prefix_data w free hit
  have bound : S ⊆ Finset.range 348 := fun i hi => Finset.mem_range.mpr ((mem i).mp hi).1
  obtain ⟨M, incl, hbound, good, saturated⟩ := maximal_extension S _ bound hfree
  obtain ⟨c, hc₁, hc₂, hred⟩ := center
  have hcenter : c ∈ M := incl ((mem c).mpr ⟨by omega, hred⟩)
  have covers (a d : ℕ) (hd : 0 < d) (he : a + 18 * d < 348) : ∃ t : Fin 19, a + t.val * d ∈ M := by
    obtain ⟨t, ht⟩ := hhit a d hd he
    exact ⟨t, incl ht⟩
  by_cases endpoint : w 348 = true
  · exact endpoint
  have incoming (d : Fin 19) : ∃ x ∈ M, 0 < 348 - x ∧
      348 - x ≤ 18 * (d.val + 1) ∧ (d.val + 1) ∣ (348 - x) := by
    let step := d.val + 1
    let start := 348 - 18 * step
    have hd : 0 < step := Nat.succ_pos _
    have edge : start + 18 * step = 348 := by dsimp [start, step]; omega
    obtain ⟨t, ht⟩ := hit start step hd (by omega)
    have short : t.val < 18 := by
      by_contra! late
      have last : t.val = 18 := by omega
      exact endpoint (by simpa only [last, edge] using ht)
    have hmul := Nat.mul_lt_mul_of_pos_right short hd
    let x := start + t.val * step
    have inside : x < 348 := by dsimp [x]; omega
    have delta : 348 - x = (18 - t.val) * step := by
      rw [Nat.sub_mul]
      dsimp only [x]; omega
    refine ⟨x, incl ((mem x).mpr ⟨inside, ht⟩), by omega, ?_, ?_⟩
    · change 348 - x ≤ 18 * step
      dsimp only [x]; omega
    · refine ⟨18 - t.val, ?_⟩
      change 348 - x = step * (18 - t.val)
      exact delta.trans (Nat.mul_comm _ _)
  have row : ∃ a d : ℕ, 0 < d ∧ a + 18 * d = 348 ∧
      ∀ t : Fin 18, a + t.val * d ∉ M := by
    by_cases pattern : ∃ a h : ℕ, 0 < h ∧ a + 54 * h = 348 ∧
        ∀ u ∈ ([17, 20, 22, 29, 31, 34] : List ℕ), a + u * h ∈ M
    · obtain ⟨a, h, hh, edge, red⟩ := pattern
      exact ⟨a, 3 * h, by omega, by omega, six_red_force_blue M a h hh good red⟩
    · exact test M hbound ⟨c, hcenter, hc₁, hc₂⟩ good covers
        (fun x hx => saturated x (Finset.mem_range.mpr hx)) (six_predecessors M incoming)
        (fun a h hh edge red => pattern ⟨a, h, hh, edge, red⟩)
  obtain ⟨a, d, hd, hend, blue⟩ := row
  obtain ⟨t, ht⟩ := hit a d hd (by omega)
  by_cases last : t.val = 18
  · simpa only [last, hend] using ht
  · have htlt : t.val < 18 := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right htlt hd
    have inside : a + t.val * d < 348 := by omega
    have hred := incl ((mem _).mpr ⟨inside, ht⟩)
    exact False.elim (blue ⟨t.val, htlt⟩ hred)

lemma left_endpoint (test : H1) (w : ℕ → Bool)
    (free : ∀ a d : ℕ, 0 < d → a + 2 * d < 349 →
      w a = true → w (a + d) = true → w (a + 2 * d) ≠ true)
    (hit : ∀ a d : ℕ, 0 < d → a + 18 * d < 349 → ∃ t : Fin 19, w (a + t.val * d) = true)
    (center : ∃ c : ℕ, 172 ≤ c ∧ c ≤ 176 ∧ w c = true) : w 0 = true := by
  let rev (x : ℕ) := w (348 - x)
  have free' (a d : ℕ) (hd : 0 < d) (he : a + 2 * d < 349)
      (h0 : rev a = true) (h1 : rev (a + d) = true) (h2 : rev (a + 2 * d) = true) : False := by
    let b := 348 - (a + 2 * d)
    have middle : b + d = 348 - (a + d) := by dsimp [b]; omega
    have last : b + 2 * d = 348 - a := by dsimp [b]; omega
    exact free b d hd (by omega) h2 (by simpa only [middle] using h1)
      (by simpa only [last] using h0)
  have hit' (a d : ℕ) (hd : 0 < d) (he : a + 18 * d < 349) :
      ∃ t : Fin 19, rev (a + t.val * d) = true := by
    let b := 348 - (a + 18 * d)
    have end' : b + 18 * d = 348 - a := by dsimp [b]; omega
    obtain ⟨t, ht⟩ := hit b d hd (by omega)
    have hmul := Nat.mul_le_mul_right d (show t.val ≤ 18 from by omega)
    refine ⟨⟨18 - t.val, by omega⟩, ?_⟩
    change w (348 - (a + (18 - t.val) * d)) = true
    rw [Nat.sub_mul]
    have eq : 348 - (a + (18 * d - t.val * d)) = b + t.val * d := by dsimp [b]; omega
    simpa only [eq] using ht
  obtain ⟨c, hlo, hhi, hred⟩ := center
  have cr : rev (348 - c) = true := by
    change w (348 - (348 - c)) = true
    simpa only [show 348 - (348 - c)=c from by omega] using hred
  exact right_endpoint test rev free' hit' ⟨348 - c, by omega, by omega, cr⟩

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_19_R1.H1 := by
  intro blue_test red_test reflection_test r j _ hj hanchor hgap
  classical
  let w (x : ℕ) := r (Fin.ofNat 349 x)
  by_contra none
  have free (a d : ℕ) (hd : 0 < d) (he : a + 2 * d < 349)
      (h0 : w a = true) (h1 : w (a + d) = true) (h2 : w (a + 2 * d) = true) : False := by
    apply none
    refine ⟨true, ⟨a, by omega⟩, ⟨d, by omega⟩, hd, he, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    change w (a + t.val * d) = true
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 from by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  have hit (a d : ℕ) (hd : 0 < d) (he : a + 18 * d < 349) : ∃ t : Fin 19, w (a + t.val * d) = true := by
    by_contra no_red
    apply none
    refine ⟨false, ⟨a, by omega⟩, ⟨d, by omega⟩, hd, he, ?_⟩
    intro t _
    change w (a + t.val * d) = false
    cases e : w (a + t.val * d) with
    | false => rfl
    | true => exact (no_red ⟨t, e⟩).elim
  have anchor : w (174 - j.val) = true := hanchor
  have center : ∃ c : ℕ, 172 ≤ c ∧ c ≤ 176 ∧ w c = true :=
    ⟨174 - j.val, by omega, by omega, anchor⟩
  have right := right_endpoint blue_test w free hit center
  have left := left_endpoint blue_test w free hit center
  have hjpos : 1 ≤ j.val := by
    by_contra! zero
    have mid : w 174 = true := by simpa [show j.val = 0 from by omega] using anchor
    exact free 0 174 (by decide) (by decide) left mid right
  obtain ⟨S, mem, hfree, hhit⟩ := prefix_data w free hit
  obtain ⟨M, incl, hzero, hnear, covers, each_private⟩ := minimal_transversal S (174 - j.val)
    ((mem 0).mpr ⟨by decide, left⟩) ((mem _).mpr ⟨by omega, anchor⟩) hhit
  have bound : M ⊆ Finset.range 348 := fun x hx => Finset.mem_range.mpr ((mem x).mp (incl hx)).1
  have gap (x : ℕ) (hx : x ∈ M) (hlo : 174 - j.val < x) (hhi : x < 174 + j.val) : False := by
    obtain ⟨hx348, hred⟩ := (mem x).mp (incl hx)
    let u := Fin.ofNat 349 x
    have val : u.val = x := Nat.mod_eq_of_lt (by omega)
    have hblue := hgap u (by simpa only [val] using hlo) (by simpa only [val] using hhi)
    change w x = false at hblue
    simp [hred] at hblue
  let R (x : ℕ) := x = 348 ∨ x ∈ M
  have red (x : ℕ) (hx : R x) : w x = true := by
    rcases hx with e | h
    · exact e ▸ right
    · exact ((mem x).mp (incl h)).2
  have coverR (a d : ℕ) (hd : 0 < d) (he : a+18*d ≤ 348) : ∃ t : Fin 19, R (a+t.val*d) := by
    by_cases e : a+18*d = 348
    · exact ⟨⟨18, by decide⟩, Or.inl e⟩
    obtain ⟨t, ht⟩ := covers a d hd (by omega)
    exact ⟨t, Or.inr ht⟩
  have gapR (x : ℕ) (lo : 174-j.val < x) (hi : x < 174+j.val) : ¬ R x :=
    fun h => h.elim (by omega) (fun hx => gap x hx lo hi)
  have mixed := triple_in_reflected_union reflection_test j.val ⟨hjpos, hj⟩ R
    (Or.inl rfl) (Or.inr hnear) gapR coverR
    (fun a d hd he h0 h1 h2 => free a d hd (by omega) (red _ h0) (red _ h1) (red _ h2))
  obtain ⟨a, d, hd, hend, ha, hb⟩ := red_test j.val hjpos hj M bound hzero hnear gap
    (fun a d hd ha hb hc => hfree a d hd (incl ha) (incl hb) (incl hc)) covers each_private mixed
  exact free a d hd (by omega) ((mem _).mp (incl ha)).2 ((mem _).mp (incl hb)).2
    (by simpa only [hend] using right)

end OMA.R_Green14_W_3_19_R1_H1_R1
