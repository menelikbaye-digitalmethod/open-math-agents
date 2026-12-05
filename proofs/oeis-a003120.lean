import OMAStatements.S_oeis_a003120

open OMA.S_oeis_a003120
open PowerSeries

deriving instance DecidableEq for OTree, OForest

private def permits (t : OTree) (r : OForest) : Bool :=
  match r with
  | .nil => true
  | .cons u _ => t.cmp u != .lt

private theorem permits_iff (t : OTree) (r : OForest) :
    permits t r = true ↔ r.Below t := by
  cases r <;> simp [permits, OForest.Below]

private def forests : ℕ → List OForest
  | 0 => [.nil]
  | n + 1 => (List.range (n + 1)).flatMap fun k =>
      if _h : k ≤ n then
        (forests k).flatMap fun cs =>
          ((forests (n - k)).filter (permits (.node cs))).map (.cons (.node cs))
      else []
termination_by n => n
decreasing_by all_goals omega

private theorem mem_forests (n : ℕ) (f : OForest) :
    f ∈ forests n ↔ f.nodes = n ∧ f.Sorted := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero =>
      rw [forests]
      cases f with
      | nil => simp [OForest.nodes, OForest.Sorted]
      | cons t r =>
        cases t
        simp [OForest.nodes, OTree.nodes]
    | succ n =>
      rw [forests]
      constructor
      · intro hf
        obtain ⟨k, hk, hf⟩ := List.mem_flatMap.mp hf
        have hkn : k ≤ n := by
          have := List.mem_range.mp hk
          omega
        rw [dif_pos hkn] at hf
        obtain ⟨cs, hcs, hf⟩ := List.mem_flatMap.mp hf
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
        obtain ⟨hr, hab⟩ := List.mem_filter.mp hr
        obtain ⟨hc, hcs⟩ := (ih k (by omega) cs).mp hcs
        obtain ⟨he, hr⟩ := (ih (n - k) (by omega) r).mp hr
        exact ⟨by simp [OForest.nodes, OTree.nodes, hc, he]; omega,
          ⟨hcs, hr, (permits_iff _ _).mp hab⟩⟩
      · rintro ⟨he, hs⟩
        cases f with
        | nil => simp [OForest.nodes] at he
        | cons t r =>
          obtain ⟨cs⟩ := t
          have hkn : cs.nodes ≤ n := by
            simp [OForest.nodes, OTree.nodes] at he
            omega
          have hrn : r.nodes = n - cs.nodes := by
            simp [OForest.nodes, OTree.nodes] at he
            omega
          obtain ⟨hcs, hr, hp⟩ := hs
          apply List.mem_flatMap.mpr
          refine ⟨cs.nodes, List.mem_range.mpr (by omega), ?_⟩
          rw [dif_pos hkn]
          apply List.mem_flatMap.mpr
          refine ⟨cs, (ih _ (by omega) cs).mpr ⟨rfl, hcs⟩, ?_⟩
          exact List.mem_map.mpr ⟨r, List.mem_filter.mpr
            ⟨(ih _ (by omega) r).mpr ⟨hrn, hr⟩, (permits_iff _ _).mpr hp⟩, rfl⟩

private def counted (n : ℕ) : List OTree :=
  ((forests n).map OTree.node).filter fun t => t.omega == 1

private theorem nodup_flat {α β : Type} {l : List α} {f : α → List β}
    (hn : l.Nodup) (h : ∀ i ∈ l, (f i).Nodup)
    (sep : ∀ i j b, b ∈ f i → b ∈ f j → i = j) :
    (l.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨h, hn.imp ?_⟩
  intro i j hne z hi hj
  exact hne (sep i j z hi hj)

private theorem forests_nodup (n : ℕ) : (forests n).Nodup := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [forests]
    | succ n =>
      rw [forests]
      apply nodup_flat List.nodup_range
      · intro k hk
        have hkn : k ≤ n := by
          have := List.mem_range.mp hk
          omega
        rw [dif_pos hkn]
        apply nodup_flat (ih k (by omega))
        · intro cs _
          exact ((ih (n - k) (by omega)).filter _).map (by
            intro x y e
            cases e
            rfl)
        · intro cs ds f hcs hds
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hcs
          obtain ⟨s, _, he⟩ := List.mem_map.mp hds
          exact OTree.node.inj (OForest.cons.inj he).1 |>.symm
      · intro k l f hk hl
        have hkn : k ≤ n := by
          by_contra h
          simp [h] at hk
        have hln : l ≤ n := by
          by_contra h
          simp [h] at hl
        rw [dif_pos hkn] at hk
        rw [dif_pos hln] at hl
        obtain ⟨cs, hc, hf⟩ := List.mem_flatMap.mp hk
        obtain ⟨ds, hd, hf'⟩ := List.mem_flatMap.mp hl
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
        obtain ⟨s, _, he⟩ := List.mem_map.mp hf'
        have hcd : ds = cs := OTree.node.inj (OForest.cons.inj he).1
        obtain ⟨e₁, _⟩ := (mem_forests _ _).mp hc
        obtain ⟨e₂, _⟩ := (mem_forests _ _).mp hd
        rw [hcd, e₁] at e₂
        exact e₂

private theorem actual_count (n : ℕ) : a (n + 1) = (counted n).length := by
  have hset : {t : OTree | t.Sorted ∧ t.nodes = n + 1 ∧ t.omega = 1} =
      (↑(counted n).toFinset : Set OTree) := by
    ext t
    obtain ⟨cs⟩ := t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, counted, List.mem_filter,
      List.mem_map, beq_iff_eq, OTree.nodes]
    constructor
    · rintro ⟨hs, hn, ho⟩
      have hn' : cs.nodes = n := by omega
      exact ⟨⟨cs, (mem_forests _ _).mpr ⟨hn', hs⟩, rfl⟩, ho⟩
    · rintro ⟨⟨ds, hd, he⟩, ho⟩
      cases he
      obtain ⟨hn, hs⟩ := (mem_forests _ _).mp hd
      exact ⟨hs, by omega, ho⟩
  rw [a, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
  exact ((forests_nodup n).map (by intro x y h; cases h; rfl)).filter _

private def enumerate : ℕ → ℕ → List OForest
  | 0, _ => []
  | _ + 1, 0 => [.nil]
  | fuel + 1, n + 1 => (List.range (n + 1)).flatMap fun k =>
      (enumerate fuel k).flatMap fun cs =>
        ((enumerate fuel (n - k)).filter (permits (.node cs))).map (.cons (.node cs))

private theorem enumerate_eq (fuel n : ℕ) (hn : n < fuel) :
    enumerate fuel n = forests n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero => simp [enumerate, forests]
    | succ n =>
      rw [enumerate, forests]
      apply List.flatMap_congr
      intro k hk
      have hkn : k ≤ n := by
        have := List.mem_range.mp hk
        omega
      rw [dif_pos hkn, ih k (by omega), ih (n - k) (by omega)]

private def computedCount (n : ℕ) : ℕ :=
  (((enumerate (n + 1) n).map OTree.node).filter fun t => t.omega == 1).length

private theorem computedCount_eq (n : ℕ) : computedCount n = (counted n).length := by
  simp only [computedCount, counted, enumerate_eq (n + 1) n (by omega)]

private theorem c6 : (counted 6).length = 31 := by
  rw [← computedCount_eq]
  decide +kernel

private theorem c7 : (counted 7).length = 66 := by
  rw [← computedCount_eq]
  decide +kernel

private theorem c8 : (counted 8).length = 159 := by
  rw [← computedCount_eq]
  decide +kernel

private theorem c9 : (counted 9).length = 365 := by
  rw [← computedCount_eq]
  decide +kernel

private theorem c10 : (counted 10).length = 900 := by
  rw [← computedCount_eq]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003120.main) := by
  intro h
  let F : PowerSeries ℤ := PowerSeries.mk (fun m : ℕ => (a (m + 1) : ℤ))
  have hf : F * (-1 + 3 * X + X ^ 2 - 7 * X ^ 3 + 3 * X ^ 4) =
      -(X - 1) * (3 * X ^ 2 + X - 1) := h
  have hl : F * (-1 + 3 * X + X ^ 2 - 7 * X ^ 3 + 3 * X ^ 4) =
      -F + (3 : ℤ) • (F * X ^ 1) + F * X ^ 2 -
        (7 : ℤ) • (F * X ^ 3) + (3 : ℤ) • (F * X ^ 4) := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have hr : -(X - 1) * (3 * X ^ 2 + X - 1 : PowerSeries ℤ) =
      -(3 : ℤ) • X ^ 3 + (2 : ℤ) • X ^ 2 + (2 : ℤ) • X ^ 1 - X ^ 0 := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [hl, hr] at hf
  have hh := congrArg (PowerSeries.coeff 10) hf
  simp only [map_add, map_sub, map_neg, map_zsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk] at hh
  norm_num at hh
  rw [actual_count 6, actual_count 7, actual_count 8, actual_count 9, actual_count 10,
    c6, c7, c8, c9, c10] at hh
  norm_num at hh