import OMAStatements.S_arxiv_2611_20267

namespace OMA.R_arxiv_2611_20267_R1

open Classical
open OMA.S_arxiv_2611_20267

/-- Tame/wild Borel graph-coloring bifurcation on the free part of `{0, 1}^{ℕ^d}` for `d ≥ 2`
(Schneider, arXiv:2611.20267, Theorem 5.8 for `d = 2` and Section 1 / Section 10 reduction for
`d ≥ 3`): for every dimension `d ≥ 2` and radius `n ≥ 1`, there is a `ShiftEquivalent`-invariant
measurable wild subset `W` whose tame free complement is topologically dense in `Configuration d`,
such that the distance-`n` shift graph on the tame free part admits a finite measurable coloring
and `ShiftEquivalent` restricted to `W` Borel-reduces to `TailEquivalent`. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, 1 ≤ n →
    ∃ (K : ℕ) (W : Set (Configuration d)) (c : Configuration d → Fin K)
      (f : Configuration d → (ℕ → ℕ → Bool)),
      MeasurableSet W ∧ Measurable c ∧ Measurable f ∧
      (∀ x y : Configuration d, x ∈ W → ShiftEquivalent x y → y ∈ W) ∧
      (∀ (m : ℕ) (p : Configuration d), ∃ x : Configuration d, x ∉ W ∧
        (∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, x (k + u) = x (k + v)) → u = v) ∧
        ∀ k : Fin d → ℕ, (∀ i : Fin d, k i < m) → x k = p k) ∧
      (∀ x y : Configuration d,
        (∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, x (k + u) = x (k + v)) → u = v) →
        (∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, y (k + u) = y (k + v)) → u = v) →
        x ∉ W → y ∉ W →
        (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < n ∧ b i < n) ∧ a ≠ b ∧
          ∀ k : Fin d → ℕ, x (k + a) = y (k + b)) → c x ≠ c y) ∧
      (∀ x y : Configuration d, x ∈ W → y ∈ W →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)))

/-- Hypersmoothness of `ShiftEquivalent` on non-box-periodic configurations in `{0, 1}^{ℕ^d}` for
`d ≥ 2` (Schneider, arXiv:2611.20267, Section 6 rank-1 periodic analysis for `d = 2` and
lower-rank periodic strata for `d ≥ 3`): for every `d ≥ 2`, `ShiftEquivalent` restricted to
periodic configurations that are not eventually periodic along every coordinate axis Borel-reduces
to `TailEquivalent`. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d,
        (∃ u v : Fin d → ℕ, u ≠ v ∧ ∀ k : Fin d → ℕ, x (k + u) = x (k + v)) →
        ¬ (∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
            ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)) →
        (∃ u v : Fin d → ℕ, u ≠ v ∧ ∀ k : Fin d → ℕ, y (k + u) = y (k + v)) →
        ¬ (∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
            ∀ k : Fin d → ℕ, y (k + c + Pi.single i p) = y (k + c)) →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y))

/-! ### Section 1: Measurability primitives, shift algebra, Fact 2.1.1(ii), and Lemma 3.2 -/

lemma shiftEquivalent_refl {d : ℕ} (x : Configuration d) : ShiftEquivalent x x :=
  ⟨0, 0, fun _ => rfl⟩

lemma shiftEquivalent_symm {d : ℕ} {x y : Configuration d} (h : ShiftEquivalent x y) :
    ShiftEquivalent y x := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨b, a, fun k => (hab k).symm⟩

lemma shiftEquivalent_trans {d : ℕ} {x y z : Configuration d}
    (hxy : ShiftEquivalent x y) (hyz : ShiftEquivalent y z) : ShiftEquivalent x z := by
  rcases hxy with ⟨a, b, hab⟩
  rcases hyz with ⟨c, e, hce⟩
  refine ⟨a + c, b + e, fun k => ?_⟩
  have h1 : x (k + (a + c)) = y ((k + c) + b) := by
    have := hab (k + c)
    simpa [add_assoc, add_comm, add_left_comm] using this
  have h2 : y ((k + c) + b) = z (k + (b + e)) := by
    have := hce (k + b)
    simpa [add_assoc, add_comm, add_left_comm] using this
  exact h1.trans h2

lemma tailEquivalent_refl (x : ℕ → ℕ → Bool) : TailEquivalent x x :=
  ⟨0, fun _ => rfl⟩

lemma tailEquivalent_symm {x y : ℕ → ℕ → Bool} (h : TailEquivalent x y) :
    TailEquivalent y x := by
  rcases h with ⟨N, hN⟩
  exact ⟨N, fun k => (hN k).symm⟩

lemma tailEquivalent_trans {x y z : ℕ → ℕ → Bool}
    (hxy : TailEquivalent x y) (hyz : TailEquivalent y z) : TailEquivalent x z := by
  rcases hxy with ⟨N₁, h₁⟩
  rcases hyz with ⟨N₂, h₂⟩
  refine ⟨N₁ + N₂, fun k => ?_⟩
  have ha : x (N₁ + N₂ + k) = y (N₁ + N₂ + k) := by
    simpa [add_assoc] using h₁ (N₂ + k)
  have hb : y (N₁ + N₂ + k) = z (N₁ + N₂ + k) := by
    simpa [add_assoc, add_left_comm, add_comm] using h₂ (N₁ + k)
  exact ha.trans hb

lemma measurable_of_levelSets {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] (f : α → β) (hf : ∀ b : β, MeasurableSet {x : α | f x = b}) :
    Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ b ∈ s, {x : α | f x = b} := by
    ext x
    simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) (fun b _ => hf b)

lemma measurableSet_eq_countable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] [MeasurableSingletonClass β] {f g : α → β}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : α | f x = g x} := by
  have h : {x : α | f x = g x} = ⋃ b : β, ({x : α | f x = b} ∩ {x : α | g x = b}) := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hfg => ⟨f x, rfl, hfg.symm⟩, fun ⟨b, hfb, hgb⟩ => hfb.trans hgb.symm⟩
  rw [h]
  exact MeasurableSet.iUnion (fun b =>
    (hf (measurableSet_singleton b)).inter (hg (measurableSet_singleton b)))

lemma natFindDite_spec {P : ℕ → Prop} [DecidablePred P] (h : ∃ n : ℕ, P n) :
    P (if h' : ∃ n : ℕ, P n then Nat.find h' else 0) := by
  rw [dif_pos h]
  exact Nat.find_spec h

lemma natFindDite_min' {P : ℕ → Prop} [DecidablePred P] {m : ℕ} (hm : P m) :
    (if h' : ∃ n : ℕ, P n then Nat.find h' else 0) ≤ m := by
  have h : ∃ n : ℕ, P n := ⟨m, hm⟩
  rw [dif_pos h]
  exact Nat.find_min' h hm

lemma measurable_natFind {α : Type*} [MeasurableSpace α] (P : ℕ → α → Prop)
    [∀ x, DecidablePred (fun n => P n x)]
    (hP : ∀ n : ℕ, MeasurableSet {x : α | P n x}) :
    Measurable (fun x : α => if h : ∃ n : ℕ, P n x then Nat.find h else 0) := by
  apply measurable_of_levelSets
  intro b
  by_cases hb : b = 0
  · subst hb
    have hset : {x : α | (if h : ∃ n : ℕ, P n x then Nat.find h else 0) = 0} =
        {x : α | P 0 x} ∪ (⋃ n : ℕ, {x : α | P n x})ᶜ := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      by_cases hx : ∃ n : ℕ, P n x
      · rw [dif_pos hx]
        constructor
        · intro h0
          left
          have := Nat.find_spec hx
          rwa [h0] at this
        · intro h
          rcases h with h0 | hnone
          · exact Nat.le_zero.mp (Nat.find_min' hx h0)
          · rcases hx with ⟨n, hn⟩
            exact False.elim (hnone n hn)
      · rw [dif_neg hx]
        simp only [true_iff]
        right
        intro n hn
        exact hx ⟨n, hn⟩
    rw [hset]
    exact (hP 0).union (MeasurableSet.iUnion hP).compl
  · have hset : {x : α | (if h : ∃ n : ℕ, P n x then Nat.find h else 0) = b} =
        {x : α | P b x} ∩ ⋂ m : Fin b, {x : α | P m.val x}ᶜ := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      by_cases hx : ∃ n : ℕ, P n x
      · rw [dif_pos hx]
        constructor
        · intro hfb
          refine ⟨?_, fun m => ?_⟩
          · have := Nat.find_spec hx
            rwa [hfb] at this
          · have hm : m.val < Nat.find hx := by
              rw [hfb]
              exact m.isLt
            exact Nat.find_min hx hm
        · rintro ⟨hpb, hmin⟩
          apply le_antisymm
          · exact Nat.find_min' hx hpb
          · by_contra hlt
            have hlt' : Nat.find hx < b := Nat.lt_of_not_ge hlt
            exact hmin ⟨Nat.find hx, hlt'⟩ (Nat.find_spec hx)
      · rw [dif_neg hx]
        constructor
        · intro h0b
          exact False.elim (hb h0b.symm)
        · rintro ⟨hpb, _⟩
          exact False.elim (hx ⟨b, hpb⟩)
    rw [hset]
    exact (hP b).inter (MeasurableSet.iInter (fun m => (hP m.val).compl))

lemma measurable_shift {d : ℕ} (a : Fin d → ℕ) :
    Measurable (fun x : Configuration d => fun k : Fin d → ℕ => x (k + a)) := by
  rw [measurable_pi_iff]
  intro k
  exact measurable_pi_apply (k + a)

lemma measurable_padShift {d : ℕ} (u v : Fin d → ℕ) :
    Measurable (fun x : Configuration d => fun i : Fin d → ℕ =>
      if ∀ j : Fin d, v j ≤ i j then x (i - v + u) else false) := by
  rw [measurable_pi_iff]
  intro i
  by_cases h : ∀ j : Fin d, v j ≤ i j
  · have hfn : (fun x : Configuration d =>
        if ∀ j : Fin d, v j ≤ i j then x (i - v + u) else false) =
        (fun x : Configuration d => x (i - v + u)) := by
      funext x; rw [if_pos h]
    rw [hfn]
    exact measurable_pi_apply (i - v + u)
  · have hfn : (fun x : Configuration d =>
        if ∀ j : Fin d, v j ≤ i j then x (i - v + u) else false) =
        (fun _ : Configuration d => false) := by
      funext x; rw [if_neg h]
    rw [hfn]
    exact measurable_const

lemma padShift_shift_eq {d : ℕ} (u v : Fin d → ℕ) (x : Configuration d) :
    (fun k : Fin d → ℕ =>
      (if ∀ j : Fin d, v j ≤ (k + v) j then x ((k + v) - v + u) else false)) =
    (fun k : Fin d → ℕ => x (k + u)) := by
  funext k
  have hv : ∀ j : Fin d, v j ≤ (k + v) j := fun j => Nat.le_add_left (v j) (k j)
  have hsub : (k + v) - v = k := by
    funext j
    exact Nat.add_sub_cancel (k j) (v j)
  rw [if_pos hv, hsub]

lemma measurableSet_cfgEq {d : ℕ} {f g : Configuration d → Configuration d}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : Configuration d | f x = g x} := by
  rcases exists_surjective_nat (Fin d → ℕ) with ⟨e, he⟩
  have hset : {x : Configuration d | f x = g x} =
      ⋂ n : ℕ, {x : Configuration d | f x (e n) = g x (e n)} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iInter]
    constructor
    · intro h n
      rw [h]
    · intro h
      funext k
      rcases he k with ⟨n, rfl⟩
      exact h n
  rw [hset]
  exact MeasurableSet.iInter (fun n =>
    measurableSet_eq_countable ((measurable_pi_apply (e n)).comp hf)
      ((measurable_pi_apply (e n)).comp hg))

/-- Kechris-Louveau / Schneider Fact 2.1.1(ii): Borel reducibility to `TailEquivalent` on a subset
`A` is equivalent to `ShiftEquivalent` on `A` being the increasing union of smooth Borel
equivalence relations into `ℕ → Bool`. -/
lemma hypersmooth_iff_tailEquivalent {d : ℕ} (A : Set (Configuration d)) :
    (∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ A → y ∈ A →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y))) ↔
    (∃ g : ℕ → Configuration d → (ℕ → Bool),
      (∀ n : ℕ, Measurable (g n)) ∧
      (∀ (n : ℕ) (x y : Configuration d), x ∈ A → y ∈ A → g n x = g n y → g (n + 1) x = g (n + 1) y) ∧
      (∀ x y : Configuration d, x ∈ A → y ∈ A →
        (ShiftEquivalent x y ↔ ∃ n : ℕ, g n x = g n y))) := by
  constructor
  · rintro ⟨f, hf, hiff⟩
    let g : ℕ → Configuration d → (ℕ → Bool) :=
      fun n x p => f x (n + p.unpair.1) p.unpair.2
    refine ⟨g, ?_, ?_, ?_⟩
    · intro n
      rw [measurable_pi_iff]
      intro p
      exact (measurable_pi_apply p.unpair.2).comp ((measurable_pi_apply (n + p.unpair.1)).comp hf)
    · intro n x y _ _ hgn
      funext p
      have hpair := congr_fun hgn (Nat.pair (1 + p.unpair.1) p.unpair.2)
      simpa [g, Nat.unpair_pair, add_assoc, add_left_comm, add_comm] using hpair
    · intro x y hx hy
      rw [hiff x y hx hy]
      constructor
      · rintro ⟨N, hN⟩
        refine ⟨N, ?_⟩
        funext p
        exact congr_fun (hN p.unpair.1) p.unpair.2
      · rintro ⟨N, hN⟩
        refine ⟨N, fun k => ?_⟩
        funext m
        have hpair := congr_fun hN (Nat.pair k m)
        simpa [g, Nat.unpair_pair] using hpair
  · rintro ⟨g, hg, hmono, hiff⟩
    refine ⟨fun x n => g n x, ?_, ?_⟩
    · rw [measurable_pi_iff]
      exact hg
    · intro x y hx hy
      rw [hiff x y hx hy]
      constructor
      · rintro ⟨N, hN⟩
        refine ⟨N, fun k => ?_⟩
        induction k with
        | zero => simpa using hN
        | succ k ih =>
          have hstep := hmono (N + k) x y hx hy ih
          simpa [add_assoc] using hstep
      · rintro ⟨N, hN⟩
        exact ⟨N, by simpa using hN 0⟩

/-- Schneider Lemma 3.2(i) (`lem:piecewiseHS`): countable invariant measurable union of sets on
which `ShiftEquivalent` Borel-reduces to `TailEquivalent`. -/
lemma countable_invariant_union_reduces {d : ℕ}
    (A : ℕ → Set (Configuration d))
    (hMeas : ∀ n : ℕ, MeasurableSet (A n))
    (hInv : ∀ (n : ℕ) (x y : Configuration d), x ∈ A n → ShiftEquivalent x y → y ∈ A n)
    (hRed : ∀ n : ℕ, ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ A n → y ∈ A n →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y))) :
    ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, (x ∈ ⋃ n : ℕ, A n) → (y ∈ ⋃ n : ℕ, A n) →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
  choose fn hfn_meas hfn_spec using hRed
  let P : ℕ → Configuration d → Prop := fun n x => x ∈ A n
  let idx : Configuration d → ℕ :=
    fun x => if h : ∃ n : ℕ, P n x then Nat.find h else 0
  have hidx_meas : Measurable idx :=
    measurable_natFind P hMeas
  let f : Configuration d → (ℕ → ℕ → Bool) :=
    fun x m j =>
      if m % 2 = 0 then fn (idx x) x (m / 2) j
      else decide (j = idx x)
  refine ⟨f, ?_, ?_⟩
  · rw [measurable_pi_iff]
    intro m
    rw [measurable_pi_iff]
    intro j
    by_cases hm : m % 2 = 0
    · have hval : (fun x : Configuration d => f x m j) =
          (fun x : Configuration d => fn (idx x) x (m / 2) j) := by
        funext x; simp [f, hm]
      rw [hval]
      apply measurable_of_levelSets
      intro b
      have hset : {x : Configuration d | fn (idx x) x (m / 2) j = b} =
          ⋃ r : ℕ, ({x : Configuration d | idx x = r} ∩
            {x : Configuration d | fn r x (m / 2) j = b}) := by
        ext x
        simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hb => ⟨idx x, rfl, hb⟩, fun ⟨r, hr, hb⟩ => hr ▸ hb⟩
      rw [hset]
      exact MeasurableSet.iUnion (fun r =>
        (hidx_meas (measurableSet_singleton r)).inter
          (((measurable_pi_apply j).comp ((measurable_pi_apply (m / 2)).comp (hfn_meas r)))
            (measurableSet_singleton b)))
    · have hval : (fun x : Configuration d => f x m j) =
          (fun x : Configuration d => decide (j = idx x)) := by
        funext x; simp [f, hm]
      rw [hval]
      exact (Measurable.of_discrete (f := fun r : ℕ => decide (j = r))).comp hidx_meas
  · intro x y hx hy
    have hx' : ∃ n : ℕ, P n x := Set.mem_iUnion.mp hx
    have hy' : ∃ n : ℕ, P n y := Set.mem_iUnion.mp hy
    have hxA : x ∈ A (idx x) := natFindDite_spec hx'
    have hyA_self : y ∈ A (idx y) := natFindDite_spec hy'
    have hidx_eq_of_equiv : ShiftEquivalent x y → idx x = idx y := by
      intro hxy
      apply le_antisymm
      · exact natFindDite_min' (P := fun n => P n x) (hInv (idx y) y x hyA_self (shiftEquivalent_symm hxy))
      · exact natFindDite_min' (P := fun n => P n y) (hInv (idx x) x y hxA hxy)
    constructor
    · intro hxy
      have hidx_eq : idx x = idx y := hidx_eq_of_equiv hxy
      have hyA : y ∈ A (idx x) := hidx_eq.symm ▸ hyA_self
      rcases (hfn_spec (idx x) x y hxA hyA).mp hxy with ⟨N, hN⟩
      refine ⟨2 * N, fun k => ?_⟩
      funext j
      by_cases hk : (2 * N + k) % 2 = 0
      · have hdiv : (2 * N + k) / 2 = N + k / 2 := by omega
        have hj := congr_fun (hN (k / 2)) j
        dsimp [f]
        rw [if_pos hk, if_pos hk, hdiv, ← hidx_eq, hj]
      · dsimp [f]
        rw [if_neg hk, if_neg hk, hidx_eq]
    · rintro ⟨N, hN⟩
      have hodd : (N + (N + 1)) % 2 ≠ 0 := by omega
      have htag := congr_fun (hN (N + 1)) (idx x)
      dsimp [f] at htag
      rw [if_neg hodd, if_neg hodd, decide_eq_true rfl] at htag
      have hidx_eq : idx x = idx y := of_decide_eq_true htag.symm
      have hyA : y ∈ A (idx x) := hidx_eq.symm ▸ hyA_self
      apply (hfn_spec (idx x) x y hxA hyA).mpr
      refine ⟨N, fun t => ?_⟩
      funext j
      have heven : (N + (N + 2 * t)) % 2 = 0 := by omega
      have hdiv : (N + (N + 2 * t)) / 2 = N + t := by omega
      have hj := congr_fun (hN (N + 2 * t)) j
      dsimp [f] at hj
      rw [if_pos heven, if_pos heven, hdiv, ← hidx_eq] at hj
      exact hj

/-! ### Section 2: Free/Periodic geometry and Box-Periodic smoothness for all `d ≥ 1` -/

lemma free_displacement_unique {d : ℕ} {x y : Configuration d}
    (hx : ∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, x (k + u) = x (k + v)) → u = v)
    {a b c e : Fin d → ℕ}
    (hab : ∀ k : Fin d → ℕ, x (k + a) = y (k + b))
    (hce : ∀ k : Fin d → ℕ, x (k + c) = y (k + e)) :
    a + e = b + c := by
  apply hx
  intro k
  calc x (k + (a + e))
      = x ((k + e) + a) := by congr 1; funext j; dsimp; omega
    _ = y ((k + e) + b) := hab (k + e)
    _ = y ((k + b) + e) := by congr 1; funext j; dsimp; omega
    _ = x ((k + b) + c) := (hce (k + b)).symm
    _ = x (k + (b + c)) := by congr 1; funext j; dsimp; omega

lemma free_shiftEquivalent_imp {d : ℕ} {x y : Configuration d}
    (hx : ∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, x (k + u) = x (k + v)) → u = v)
    (hxy : ShiftEquivalent x y) :
    ∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, y (k + u) = y (k + v)) → u = v := by
  rcases hxy with ⟨a, b, hab⟩
  intro u v huv
  have hxeq : a + u = a + v := by
    apply hx
    intro k
    calc x (k + (a + u))
        = x ((k + u) + a) := by congr 1; funext j; dsimp; omega
      _ = y ((k + u) + b) := hab (k + u)
      _ = y ((k + b) + u) := by congr 1; funext j; dsimp; omega
      _ = y ((k + b) + v) := huv (k + b)
      _ = y ((k + v) + b) := by congr 1; funext j; dsimp; omega
      _ = x ((k + v) + a) := (hab (k + v)).symm
      _ = x (k + (a + v)) := by congr 1; funext j; dsimp; omega
  funext i
  have hi := congr_fun hxeq i
  dsimp at hi
  omega

lemma measurableSet_periodic (d : ℕ) :
    MeasurableSet {x : Configuration d |
      ∃ u v : Fin d → ℕ, u ≠ v ∧ ∀ k : Fin d → ℕ, x (k + u) = x (k + v)} := by
  rcases exists_surjective_nat (Fin d → ℕ) with ⟨e, he⟩
  have hset :
      {x : Configuration d |
        ∃ u v : Fin d → ℕ, u ≠ v ∧ ∀ k : Fin d → ℕ, x (k + u) = x (k + v)} =
      ⋃ a : ℕ, ⋃ b : ℕ,
        if e a = e b then ∅
        else {x : Configuration d | (fun k => x (k + e a)) = (fun k => x (k + e b))} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iUnion]
    constructor
    · rintro ⟨u, v, huv, h⟩
      rcases he u with ⟨a, rfl⟩
      rcases he v with ⟨b, rfl⟩
      exact ⟨a, b, by rw [if_neg huv]; exact funext h⟩
    · rintro ⟨a, b, hab⟩
      by_cases heq : e a = e b
      · rw [if_pos heq] at hab; exact False.elim hab
      · rw [if_neg heq] at hab
        exact ⟨e a, e b, heq, fun k => congr_fun hab k⟩
  rw [hset]
  refine MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun b => ?_))
  by_cases heq : e a = e b
  · rw [if_pos heq]; exact MeasurableSet.empty
  · rw [if_neg heq]
    exact measurableSet_cfgEq (measurable_shift (e a)) (measurable_shift (e b))

lemma axisPer_invariant {d : ℕ} {x y : Configuration d} {i : Fin d} {p : ℕ}
    (hxy : ShiftEquivalent x y)
    (hx : ∃ c : Fin d → ℕ, ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)) :
    ∃ c : Fin d → ℕ, ∀ k : Fin d → ℕ, y (k + c + Pi.single i p) = y (k + c) := by
  rcases hxy with ⟨a, b, hab⟩
  rcases hx with ⟨c, hc⟩
  let v : Fin d → ℕ := Pi.single i p
  refine ⟨c + b, fun k => ?_⟩
  calc y (k + (c + b) + v)
      = y ((k + c + v) + b) := by congr 1; funext j; dsimp; omega
    _ = x ((k + c + v) + a) := (hab (k + c + v)).symm
    _ = x ((k + a) + c + v) := by congr 1; funext j; dsimp; omega
    _ = x ((k + a) + c) := hc (k + a)
    _ = x ((k + c) + a) := by congr 1; funext j; dsimp; omega
    _ = y ((k + c) + b) := hab (k + c)
    _ = y (k + (c + b)) := by congr 1; funext j; dsimp; omega

lemma measurableSet_axisPer (d : ℕ) (i : Fin d) (p : ℕ) :
    MeasurableSet {x : Configuration d |
      ∃ c : Fin d → ℕ, ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)} := by
  rcases exists_surjective_nat (Fin d → ℕ) with ⟨e, he⟩
  have hset :
      {x : Configuration d |
        ∃ c : Fin d → ℕ, ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)} =
      ⋃ n : ℕ, {x : Configuration d |
        (fun k => x (k + (e n + Pi.single i p))) = (fun k => x (k + e n))} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc⟩
      rcases he c with ⟨n, rfl⟩
      exact ⟨n, funext (fun k => by rw [← add_assoc]; exact hc k)⟩
    · rintro ⟨n, hn⟩
      exact ⟨e n, fun k => by rw [add_assoc]; exact congr_fun hn k⟩
  rw [hset]
  exact MeasurableSet.iUnion (fun n =>
    measurableSet_cfgEq (measurable_shift (e n + Pi.single i p)) (measurable_shift (e n)))

lemma measurableSet_boxPeriodic (d : ℕ) :
    MeasurableSet {x : Configuration d |
      ∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
        ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)} := by
  have hset :
      {x : Configuration d |
        ∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
          ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)} =
      ⋂ i : Fin d, ⋃ p : ℕ,
        if 1 ≤ p then {x : Configuration d |
          ∃ c : Fin d → ℕ, ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)}
        else ∅ := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h i
      rcases h i with ⟨p, hp, hc⟩
      exact ⟨p, by rw [if_pos hp]; exact hc⟩
    · intro h i
      rcases h i with ⟨p, hp⟩
      by_cases hp1 : 1 ≤ p
      · rw [if_pos hp1] at hp; exact ⟨p, hp1, hp⟩
      · rw [if_neg hp1] at hp; exact False.elim hp
  rw [hset]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iUnion (fun p => ?_))
  by_cases hp1 : 1 ≤ p
  · rw [if_pos hp1]; exact measurableSet_axisPer d i p
  · rw [if_neg hp1]; exact MeasurableSet.empty

lemma strong_boxPeriodic_mod {d : ℕ} {z : Configuration d} {p : Fin d → ℕ}
    (hp : ∀ i : Fin d, 1 ≤ p i)
    (hz : ∀ (i : Fin d) (k : Fin d → ℕ), z (k + Pi.single i (p i)) = z k) :
    ∀ a : Fin d → ℕ, (fun k => z (k + a)) = (fun k => z (k + fun i => a i % p i)) := by
  have hsum : ∀ (S : ℕ) (a : Fin d → ℕ), (Finset.univ.sum a = S) →
      (fun k => z (k + a)) = (fun k => z (k + fun i => a i % p i)) := by
    intro S
    induction S using Nat.strong_induction_on with
    | h S ih =>
      intro a haS
      by_cases hbig : ∃ i : Fin d, p i ≤ a i
      · rcases hbig with ⟨i, hpi⟩
        let v : Fin d → ℕ := Pi.single i (p i)
        let a' : Fin d → ℕ := a - v
        have ha_eq : a = a' + v := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [a', v, Nat.sub_add_cancel hpi]
          · simp [a', v, Pi.single_eq_of_ne hji]
        have hstep : (fun k => z (k + a)) = (fun k => z (k + a')) := by
          funext k
          rw [ha_eq, ← add_assoc]
          exact hz i (k + a')
        have hmod_eq : (fun j => a j % p j) = (fun j => a' j % p j) := by
          funext j
          by_cases hji : j = i
          · subst hji
            have hval : a j = a' j + p j := by
              have := congr_fun ha_eq j; simpa [v] using this
            rw [hval, Nat.add_mod_right]
          · simp [a', v, Pi.single_eq_of_ne hji]
        have hlt : Finset.univ.sum a' < S := by
          have h1 : Finset.univ.sum a = Finset.univ.sum a' + p i := by
            rw [ha_eq]
            have hsum_add : Finset.univ.sum (a' + v) = Finset.univ.sum a' + Finset.univ.sum v :=
              Finset.sum_add_distrib
            have hv_sum : Finset.univ.sum v = p i := by simp [v]
            rw [hsum_add, hv_sum]
          have := hp i
          omega
        rw [hstep, hmod_eq]
        exact ih (Finset.univ.sum a') hlt a' rfl
      · push Not at hbig
        have hmod : (fun i => a i % p i) = a := by
          funext i
          exact Nat.mod_eq_of_lt (hbig i)
        rw [hmod]
  intro a
  exact hsum (Finset.univ.sum a) a rfl

/-- Step 2a: Measurable canonical minimal coordinate-period vector and strong-periodicity core
for `BoxPeriodic` configurations. -/
lemma exists_boxPeriodic_core (d : ℕ) :
    ∃ (perFn : Configuration d → (Fin d → ℕ)) (onsetFn : Configuration d → ℕ)
      (core : Configuration d → Configuration d),
      Measurable perFn ∧ Measurable onsetFn ∧ Measurable core ∧
      (∀ x k, core x k = x (k + fun _ => onsetFn x)) ∧
      (∀ x : Configuration d,
        (∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
          ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)) →
        (∀ i : Fin d, 1 ≤ perFn x i) ∧
        (∀ (i : Fin d) (k : Fin d → ℕ), core x (k + Pi.single i (perFn x i)) = core x k)) ∧
      (∀ x y : Configuration d,
        (∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
          ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)) →
        (∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
          ∀ k : Fin d → ℕ, y (k + c + Pi.single i p) = y (k + c)) →
        ShiftEquivalent x y → perFn x = perFn y) := by
  let perPred : Fin d → ℕ → Configuration d → Prop :=
    fun i p x => 1 ≤ p ∧ ∃ c : Fin d → ℕ, ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)
  have hper_meas : ∀ (i : Fin d) (p : ℕ), MeasurableSet {x : Configuration d | perPred i p x} := by
    intro i p
    by_cases hp1 : 1 ≤ p
    · have hset : {x : Configuration d | perPred i p x} =
          {x : Configuration d | ∃ c : Fin d → ℕ, ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)} := by
        ext x; simp [perPred, hp1]
      rw [hset]; exact measurableSet_axisPer d i p
    · have hset : {x : Configuration d | perPred i p x} = ∅ := by ext x; simp [perPred, hp1]
      rw [hset]; exact MeasurableSet.empty
  let rawPer : Configuration d → (Fin d → ℕ) :=
    fun x i => if h : ∃ p : ℕ, perPred i p x then Nat.find h else 0
  have hrawPer_meas : Measurable rawPer := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_natFind (perPred i) (hper_meas i)
  let perFn : Configuration d → (Fin d → ℕ) :=
    fun x i => max 1 (rawPer x i)
  have hperFn_meas : Measurable perFn := by
    rw [measurable_pi_iff]
    intro i
    exact (Measurable.of_discrete (f := fun n : ℕ => max 1 n)).comp
      ((measurable_pi_apply i).comp hrawPer_meas)
  let onsetPred : ℕ → Configuration d → Prop :=
    fun m x => ∀ i : Fin d, ∀ k : Fin d → ℕ,
      x (k + (fun _ => m) + Pi.single i (perFn x i)) = x (k + (fun _ => m))
  have honset_meas : ∀ m : ℕ, MeasurableSet {x : Configuration d | onsetPred m x} := by
    intro m
    have hset : {x : Configuration d | onsetPred m x} =
        ⋂ i : Fin d, ⋃ p : ℕ,
          ({x : Configuration d | perFn x i = p} ∩
            {x : Configuration d |
              (fun k => x (k + ((fun _ => m) + Pi.single i p))) =
              (fun k => x (k + (fun _ => m)))}) := by
      ext x
      simp only [onsetPred, Set.mem_ofPred, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx i
        exact ⟨perFn x i, rfl, funext (fun k => by rw [← add_assoc]; exact hx i k)⟩
      · intro hx i k
        rcases hx i with ⟨p, rfl, hp⟩
        rw [add_assoc]; exact congr_fun hp k
    rw [hset]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iUnion (fun p =>
      (measurableSet_eq_countable ((measurable_pi_apply i).comp hperFn_meas) measurable_const).inter
        (measurableSet_cfgEq (measurable_shift ((fun _ => m) + Pi.single i p))
          (measurable_shift (fun _ => m)))))
  let onsetFn : Configuration d → ℕ :=
    fun x => if h : ∃ m : ℕ, onsetPred m x then Nat.find h else 0
  have honsetFn_meas : Measurable onsetFn := measurable_natFind onsetPred honset_meas
  let core : Configuration d → Configuration d :=
    fun x k => x (k + fun _ => onsetFn x)
  have hcore_meas : Measurable core := by
    rw [measurable_pi_iff]
    intro k
    apply measurable_of_levelSets
    intro b
    have hset : {x : Configuration d | core x k = b} =
        ⋃ m : ℕ, ({x : Configuration d | onsetFn x = m} ∩
          {x : Configuration d | x (k + fun _ => m) = b}) := by
      ext x
      simp only [core, Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hb => ⟨onsetFn x, rfl, hb⟩, fun ⟨m, hm, hb⟩ => hm ▸ hb⟩
    rw [hset]
    exact MeasurableSet.iUnion (fun m =>
      (measurableSet_eq_countable honsetFn_meas measurable_const).inter
        (measurableSet_eq_countable (measurable_pi_apply (k + fun _ => m)) measurable_const))
  refine ⟨perFn, onsetFn, core, hperFn_meas, honsetFn_meas, hcore_meas,
    fun _ _ => rfl, ?_, ?_⟩
  · intro z hz
    have hp1 : ∀ i : Fin d, 1 ≤ perFn z i ∧ ∃ c : Fin d → ℕ,
        ∀ k : Fin d → ℕ, z (k + c + Pi.single i (perFn z i)) = z (k + c) := by
      intro i
      have hex : ∃ p : ℕ, perPred i p z := hz i
      have hspec : perPred i (rawPer z i) z := natFindDite_spec hex
      have hmax : perFn z i = rawPer z i := max_eq_right hspec.1
      rw [hmax]
      exact hspec
    refine ⟨fun i => (hp1 i).1, ?_⟩
    choose c hc using fun i => (hp1 i).2
    let m0 : ℕ := Finset.univ.sup (fun p : Fin d × Fin d => c p.1 p.2)
    have hm0 : onsetPred m0 z := by
      intro i k
      have hle : ∀ j : Fin d, c i j ≤ m0 := fun j =>
        Finset.le_sup (f := fun p : Fin d × Fin d => c p.1 p.2) (Finset.mem_univ (i, j))
      have h1 := hc i (k + ((fun _ : Fin d => m0) - c i))
      have eq1 : (k + ((fun _ : Fin d => m0) - c i)) + c i + Pi.single i (perFn z i) =
          k + (fun _ => m0) + Pi.single i (perFn z i) := by
        funext j; have := hle j; dsimp; omega
      have eq2 : (k + ((fun _ : Fin d => m0) - c i)) + c i = k + (fun _ => m0) := by
        funext j; have := hle j; dsimp; omega
      rw [eq1, eq2] at h1
      exact h1
    have hon := natFindDite_spec (P := fun m => onsetPred m z) ⟨m0, hm0⟩
    intro i k
    dsimp [core]
    have eq1 : k + Pi.single i (perFn z i) + (fun _ => onsetFn z) =
        k + (fun _ => onsetFn z) + Pi.single i (perFn z i) := by
      funext j; dsimp; omega
    rw [eq1]
    exact hon i k
  · intro x y hx hy hxy
    funext i
    have hsx : perPred i (rawPer x i) x := natFindDite_spec (hx i)
    have hsy : perPred i (rawPer y i) y := natFindDite_spec (hy i)
    have hmx : perFn x i = rawPer x i := max_eq_right hsx.1
    have hmy : perFn y i = rawPer y i := max_eq_right hsy.1
    rw [hmx, hmy]
    apply le_antisymm
    · exact natFindDite_min' (P := fun p => perPred i p x)
        ⟨hsy.1, axisPer_invariant (shiftEquivalent_symm hxy) hsy.2⟩
    · exact natFindDite_min' (P := fun p => perPred i p y)
        ⟨hsx.1, axisPer_invariant hxy hsx.2⟩

/-- Theorem F: On `BoxPeriodic` configurations in any dimension `d ≥ 1`, `ShiftEquivalent` is smooth
and Borel-reduces to `TailEquivalent`. -/
lemma boxPeriodic_reduces (d : ℕ) :
    ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d,
        (∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
          ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)) →
        (∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
          ∀ k : Fin d → ℕ, y (k + c + Pi.single i p) = y (k + c)) →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
  rcases exists_boxPeriodic_core d with
    ⟨perFn, onsetFn, core, hperFn_meas, _, hcore_meas, hcore_def, hbox_props, hper_inv⟩
  let Code := Σ M : ℕ, (Fin d → ℕ) × ((Fin d → Fin M) → Bool)
  rcases exists_surjective_nat Code with ⟨decCode, hdecCode⟩
  let g : Configuration d → (ℕ → Bool) := fun x n =>
    let c := decCode n
    let M := c.1
    let p := c.2.1
    let pat := c.2.2
    decide (perFn x = p ∧ (∀ i : Fin d, p i ≤ M) ∧
      ∃ r : Fin d → Fin M, (∀ i : Fin d, (r i : ℕ) < p i) ∧
        ∀ k : Fin d → Fin M, core x ((fun i => (k i : ℕ)) + (fun i => (r i : ℕ))) = pat k)
  have hg_meas : Measurable g := by
    rw [measurable_pi_iff]
    intro n
    dsimp only [g]
    set c := decCode n
    set M := c.1
    set p := c.2.1
    set pat := c.2.2
    let Box2M := (Fin d → Fin (2 * M)) → Bool
    let restr2M : Configuration d → Box2M :=
      fun x q => core x (fun i => (q i : ℕ))
    have hrestr_meas : Measurable restr2M := by
      rw [measurable_pi_iff]
      intro q
      exact (measurable_pi_apply (fun i => (q i : ℕ))).comp hcore_meas
    let checkBox : Box2M → Bool := fun bx =>
      decide ((∀ i : Fin d, p i ≤ M) ∧
        ∃ r : Fin d → Fin M, (∀ i : Fin d, (r i : ℕ) < p i) ∧
          ∀ k : Fin d → Fin M,
            bx (fun i => ⟨(k i : ℕ) + (r i : ℕ), by
              have hk := (k i).isLt; have hr := (r i).isLt; omega⟩) = pat k)
    have hcheck_meas : Measurable (fun x : Configuration d => checkBox (restr2M x)) :=
      (Measurable.of_discrete (f := checkBox)).comp hrestr_meas
    have hp_set : MeasurableSet {x : Configuration d | perFn x = p} :=
      measurableSet_eq_countable hperFn_meas measurable_const
    have hfun_eq : (fun x : Configuration d =>
        decide (perFn x = p ∧ (∀ i : Fin d, p i ≤ M) ∧
          ∃ r : Fin d → Fin M, (∀ i : Fin d, (r i : ℕ) < p i) ∧
            ∀ k : Fin d → Fin M, core x ((fun i => (k i : ℕ)) + (fun i => (r i : ℕ))) = pat k)) =
        (fun x : Configuration d =>
          if x ∈ {z : Configuration d | perFn z = p} then checkBox (restr2M x) else false) := by
      funext x
      by_cases h1 : perFn x = p
      · have hm : x ∈ {z : Configuration d | perFn z = p} := h1
        rw [if_pos hm]
        dsimp [checkBox, restr2M]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, h1, true_and]
        rfl
      · have hm : x ∉ {z : Configuration d | perFn z = p} := h1
        rw [if_neg hm]
        simp [h1]
    rw [hfun_eq]
    exact Measurable.ite hp_set hcheck_meas measurable_const
  refine ⟨fun x _ => g x, ?_, ?_⟩
  · rw [measurable_pi_iff]
    intro _
    exact hg_meas
  · intro x y hx hy
    rcases hbox_props x hx with ⟨hpx1, honx⟩
    rcases hbox_props y hy with ⟨hpy1, hony⟩
    have htransfer : ∀ (u v : Configuration d),
        ShiftEquivalent u v →
        (∀ i : Fin d, 1 ≤ perFn u i) →
        (∀ (i : Fin d) (k : Fin d → ℕ), core u (k + Pi.single i (perFn u i)) = core u k) →
        (∀ i : Fin d, 1 ≤ perFn v i) →
        (∀ (i : Fin d) (k : Fin d → ℕ), core v (k + Pi.single i (perFn v i)) = core v k) →
        perFn u = perFn v →
        ∀ r : Fin d → ℕ, (∀ i : Fin d, r i < perFn u i) →
          ∃ r' : Fin d → ℕ, (∀ i : Fin d, r' i < perFn v i) ∧
            (fun k => core u (k + r)) = (fun k => core v (k + r')) := by
      intro u v ⟨a, b, hab⟩ hpu honu hpv honv _ r _
      let p := perFn u
      let t : Fin d → ℕ := fun i => (p i - (a i + onsetFn v) % p i) % p i
      have hcore_u_per : ∀ (i : Fin d) (k : Fin d → ℕ),
          (fun q => core u (q + r)) (k + Pi.single i (p i)) = (fun q => core u (q + r)) k := by
        intro i k
        dsimp
        have eq1 : k + Pi.single i (p i) + r = (k + r) + Pi.single i (perFn u i) := by
          funext j; dsimp [p]; omega
        rw [eq1]
        exact honu i (k + r)
      have hmod_u := strong_boxPeriodic_mod (z := fun q => core u (q + r)) hpu hcore_u_per
        (t + a + fun _ => onsetFn v)
      have hzero : (fun i : Fin d => (t i + a i + onsetFn v) % p i) = 0 := by
        funext i
        dsimp [t]
        have hpos : 0 < p i := hpu i
        have hrem_lt : (a i + onsetFn v) % p i < p i := Nat.mod_lt _ hpos
        by_cases h0 : (a i + onsetFn v) % p i = 0
        · simp [h0]
        · have hle : (a i + onsetFn v) % p i ≤ p i := Nat.le_of_lt hrem_lt
          have hlt2 : p i - (a i + onsetFn v) % p i < p i := Nat.sub_lt hpos (Nat.pos_of_ne_zero h0)
          rw [Nat.mod_eq_of_lt hlt2, Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt hlt2,
            Nat.sub_add_cancel hle, Nat.mod_self]
      have hlhs : (fun k => core u (k + (t + a + fun _ => onsetFn v) + r)) =
          (fun k => core u (k + r)) := by
        have hmod_u' : (fun k => core u (k + (t + a + fun _ => onsetFn v) + r)) =
            (fun k => core u ((k + fun i => (t i + a i + onsetFn v) % p i) + r)) := hmod_u
        rw [hmod_u', hzero]
        simp
      have hbridge : (fun k => core u (k + (t + a + fun _ => onsetFn v) + r)) =
          (fun k => core v (k + (t + r + b + fun _ => onsetFn u))) := by
        funext k
        rw [hcore_def, hcore_def]
        have h1 := hab (k + r + t + (fun _ => onsetFn u) + (fun _ => onsetFn v))
        have eq1 : k + (t + a + fun _ => onsetFn v) + r + (fun _ => onsetFn u) =
            (k + r + t + (fun _ => onsetFn u) + (fun _ => onsetFn v)) + a := by
          funext j; dsimp; omega
        have eq2 : k + (t + r + b + fun _ => onsetFn u) + (fun _ => onsetFn v) =
            (k + r + t + (fun _ => onsetFn u) + (fun _ => onsetFn v)) + b := by
          funext j; dsimp; omega
        rw [eq1, eq2]
        exact h1
      let w : Fin d → ℕ := t + r + b + fun _ => onsetFn u
      have hmod_v := strong_boxPeriodic_mod (z := core v) hpv honv w
      refine ⟨fun i => w i % perFn v i, fun i => Nat.mod_lt _ (hpv i), ?_⟩
      exact hlhs.symm.trans (hbridge.trans hmod_v)
    constructor
    · intro hxy
      have hper_eq : perFn x = perFn y := hper_inv x y hx hy hxy
      have hg_eq : g x = g y := by
        funext n
        dsimp only [g]
        set c := decCode n
        set M := c.1
        set p := c.2.1
        set pat := c.2.2
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨hpx, hpM, r, hr, hpat⟩
          refine ⟨hper_eq.symm.trans hpx, hpM, ?_⟩
          have hr' : ∀ i : Fin d, (r i : ℕ) < perFn x i := by rw [hpx]; exact hr
          rcases htransfer x y hxy hpx1 honx hpy1 hony hper_eq (fun i => (r i : ℕ)) hr' with
            ⟨r2, hr2, heq2⟩
          have hr2p : ∀ i : Fin d, r2 i < p i := by rw [← hpx, hper_eq]; exact hr2
          refine ⟨fun i => ⟨r2 i, lt_of_lt_of_le (hr2p i) (hpM i)⟩, hr2p, fun k => ?_⟩
          have hk := congr_fun heq2 (fun i => (k i : ℕ))
          exact hk.symm.trans (hpat k)
        · rintro ⟨hpy, hpM, r, hr, hpat⟩
          refine ⟨hper_eq.trans hpy, hpM, ?_⟩
          have hr' : ∀ i : Fin d, (r i : ℕ) < perFn y i := by rw [hpy]; exact hr
          rcases htransfer y x (shiftEquivalent_symm hxy) hpy1 hony hpx1 honx hper_eq.symm
            (fun i => (r i : ℕ)) hr' with ⟨r2, hr2, heq2⟩
          have hr2p : ∀ i : Fin d, r2 i < p i := by rw [← hpy, ← hper_eq]; exact hr2
          refine ⟨fun i => ⟨r2 i, lt_of_lt_of_le (hr2p i) (hpM i)⟩, hr2p, fun k => ?_⟩
          have hk := congr_fun heq2 (fun i => (k i : ℕ))
          exact hk.symm.trans (hpat k)
      exact ⟨0, fun _ => hg_eq⟩
    · rintro ⟨_, hN⟩
      have hg_eq : g x = g y := hN 0
      let M : ℕ := (Finset.univ.sup (perFn x)) + 1
      have hpM : ∀ i : Fin d, perFn x i ≤ M := fun i =>
        Nat.le_succ_of_le (Finset.le_sup (f := perFn x) (Finset.mem_univ i))
      have hM_pos : 0 < M := Nat.succ_pos _
      let pat : (Fin d → Fin M) → Bool := fun k => core x (fun i => (k i : ℕ))
      rcases hdecCode ⟨M, (perFn x, pat)⟩ with ⟨n0, hn0⟩
      have hgx_true : g x n0 = true := by
        dsimp only [g]; rw [hn0]
        apply decide_eq_true
        refine ⟨rfl, hpM, fun _ => ⟨0, hM_pos⟩, fun i => hpx1 i, fun k => ?_⟩
        have hz : ((fun i : Fin d => (k i : ℕ)) + fun _ : Fin d => 0) = (fun i => (k i : ℕ)) :=
          funext (fun _ => rfl)
        rw [hz]
      have hgy_true : g y n0 = true := by rw [← hg_eq]; exact hgx_true
      dsimp only [g] at hgy_true; rw [hn0] at hgy_true
      simp only [decide_eq_true_eq] at hgy_true
      rcases hgy_true with ⟨hpy_eq, _, r, _, hpat_eq⟩
      have hcore_y_per : ∀ (i : Fin d) (k : Fin d → ℕ),
          (fun q => core y (q + fun j => (r j : ℕ))) (k + Pi.single i (perFn x i)) =
          (fun q => core y (q + fun j => (r j : ℕ))) k := by
        intro i k
        dsimp
        have eq1 : k + Pi.single i (perFn x i) + (fun j => (r j : ℕ)) =
            (k + fun j => (r j : ℕ)) + Pi.single i (perFn y i) := by
          rw [hpy_eq]; funext j; dsimp; omega
        rw [eq1]
        exact hony i (k + fun j => (r j : ℕ))
      have hfull_eq : core x = (fun k => core y (k + fun j => (r j : ℕ))) := by
        have hx_mod := strong_boxPeriodic_mod (z := core x) hpx1 honx
        have hy_mod := strong_boxPeriodic_mod (z := fun q => core y (q + fun j => (r j : ℕ)))
          hpx1 hcore_y_per
        funext k
        have hk1 := congr_fun (hx_mod k) 0
        have hk2 := congr_fun (hy_mod k) 0
        simp only [zero_add] at hk1 hk2
        let kFin : Fin d → Fin M := fun i =>
          ⟨k i % perFn x i, lt_of_lt_of_le (Nat.mod_lt _ (hpx1 i)) (hpM i)⟩
        have hbox := (hpat_eq kFin).symm
        dsimp [pat, kFin] at hbox
        exact hk1.trans (hbox.trans hk2.symm)
      refine ⟨(fun _ => onsetFn x), (fun j => (r j : ℕ)) + (fun _ => onsetFn y), fun k => ?_⟩
      have hk := congr_fun hfull_eq k
      rw [hcore_def, hcore_def] at hk
      have eqr : k + (fun j => (r j : ℕ)) + (fun _ => onsetFn y) =
          k + ((fun j => (r j : ℕ)) + (fun _ => onsetFn y)) := by
        funext j; dsimp; omega
      rwa [eqr] at hk

/-! ### Section 3: Finite-index super-equivalence over hypersmooth on the free part
    (Schneider Lemma 3.4 `lem:FIoverHS` + Corollary 3.6 `cor:fi2`) -/

/-- Two `k`-tuples in any type `α` differ by a permutation of `Fin k` if and only if every fiber
has the same cardinality. -/
lemma exists_perm_iff_fiber_card_eq {k : ℕ} {α : Type*} [DecidableEq α] (u v : Fin k → α) :
    (∃ π : Equiv.Perm (Fin k), ∀ i : Fin k, u i = v (π i)) ↔
    (∀ a : α, (Finset.univ.filter (fun i : Fin k => u i = a)).card =
      (Finset.univ.filter (fun i : Fin k => v i = a)).card) := by
  constructor
  · rintro ⟨π, hπ⟩ a
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hπ i, hi]
    · intro i₁ _ i₂ _ h
      exact π.injective h
    · intro j hj
      refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hπ (π.symm j), π.apply_symm_apply j, hj]
  · induction k with
    | zero =>
      intro _
      exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hcard
      have hpos : 0 < (Finset.univ.filter (fun j : Fin (k + 1) => v j = u 0)).card := by
        rw [← hcard (u 0)]
        exact Finset.card_pos.mpr ⟨0, by simp⟩
      rcases Finset.card_pos.mp hpos with ⟨j₀, hj₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
      let swap0 : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j₀
      let v' : Fin (k + 1) → α := fun j => v (swap0 j)
      have hv'0 : v' 0 = u 0 := by simp [v', swap0, hj₀]
      have hcard_v' : ∀ a : α,
          (Finset.univ.filter (fun j : Fin (k + 1) => v' j = a)).card =
          (Finset.univ.filter (fun j : Fin (k + 1) => v j = a)).card := by
        intro a
        refine Finset.card_bij (fun j _ => swap0 j) ?_ ?_ ?_
        · intro j hj
          simp only [v', Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ h; exact swap0.injective h
        · intro j hj
          refine ⟨swap0.symm j, ?_, swap0.apply_symm_apply j⟩
          simp only [v', Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa using hj
      have htail : ∀ a : α,
          (Finset.univ.filter (fun i : Fin k => u i.succ = a)).card =
          (Finset.univ.filter (fun i : Fin k => v' i.succ = a)).card := by
        intro a
        have hsplit : ∀ w : Fin (k + 1) → α,
            (Finset.univ.filter (fun i : Fin (k + 1) => w i = a)).card =
            (if w 0 = a then 1 else 0) +
            (Finset.univ.filter (fun i : Fin k => w i.succ = a)).card := by
          intro w
          rw [Fin.univ_succ, Finset.filter_cons]
          by_cases hw0 : w 0 = a
          · rw [if_pos hw0, if_pos hw0, Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm]
            rfl
          · rw [if_neg hw0, if_neg hw0, zero_add, Finset.filter_map, Finset.card_map]
            rfl
        have hu := hsplit u
        have hv := hsplit v'
        have heq := (hcard a).trans (hcard_v' a).symm
        rw [hu, hv, hv'0] at heq
        omega
      rcases ih (fun i => u i.succ) (fun i => v' i.succ) htail with ⟨π', hπ'⟩
      let liftPerm : Equiv.Perm (Fin (k + 1)) :=
        { toFun := Fin.cases 0 (fun i => (π' i).succ)
          invFun := Fin.cases 0 (fun i => (π'.symm i).succ)
          left_inv := fun x => by cases x using Fin.cases <;> simp
          right_inv := fun x => by cases x using Fin.cases <;> simp }
      refine ⟨liftPerm.trans swap0, fun x => ?_⟩
      cases x using Fin.cases with
      | zero => simp [liftPerm, swap0, hj₀.symm]
      | succ i =>
        have := hπ' i
        simpa [liftPerm, v'] using this

/-- Two `k`-tuples of infinite binary sequences `s, t : Fin k → (ℕ → Bool)` differ by a
permutation of `Fin k` if and only if for every prefix length `m` and pattern `p : Fin m → Bool`,
their prefix counts match. -/
lemma exists_perm_seq_iff_prefix_counts {k : ℕ} (s t : Fin k → (ℕ → Bool)) :
    (∃ π : Equiv.Perm (Fin k), ∀ i : Fin k, s i = t (π i)) ↔
    (∀ (m : ℕ) (p : Fin m → Bool),
      (Finset.univ.filter (fun i : Fin k => (fun j : Fin m => s i j) = p)).card =
      (Finset.univ.filter (fun i : Fin k => (fun j : Fin m => t i j) = p)).card) := by
  constructor
  · rintro ⟨π, hπ⟩ m p
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hπ i]; exact hi
    · intro i₁ _ i₂ _ h; exact π.injective h
    · intro j hj
      refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hπ (π.symm j), π.apply_symm_apply j]; exact hj
  · intro hcounts
    by_contra hno
    push Not at hno
    have hbad : ∀ π : Equiv.Perm (Fin k), ∃ n : ℕ, ∃ i : Fin k, s i n ≠ t (π i) n := by
      intro π
      rcases hno π with ⟨i, hi⟩
      have hne : ∃ n : ℕ, s i n ≠ t (π i) n := by
        by_contra hall
        push Not at hall
        exact hi (funext hall)
      rcases hne with ⟨n, hn⟩
      exact ⟨n, i, hn⟩
    choose badN badI hbad_spec using hbad
    let M : ℕ := (Finset.univ.sup badN) + 1
    have hcountsM : ∀ a : Fin M → Bool,
        (Finset.univ.filter (fun i : Fin k => (fun j : Fin M => s i j) = a)).card =
        (Finset.univ.filter (fun i : Fin k => (fun j : Fin M => t i j) = a)).card := by
      intro a
      convert hcounts M a
    rcases (exists_perm_iff_fiber_card_eq
      (fun i : Fin k => fun j : Fin M => s i j)
      (fun i : Fin k => fun j : Fin M => t i j)).mpr hcountsM with ⟨πM, hπM⟩
    have hlt : badN πM < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := badN) (Finset.mem_univ πM))
    have heq := congr_fun (hπM (badI πM)) ⟨badN πM, hlt⟩
    exact hbad_spec πM heq

/-- Theorem C (Schneider Lemma 3.4 + Corollary 3.6): If `X` is a `ShiftEquivalent`-invariant
measurable subset of `Configuration d`, and `f : ℕ → Configuration d → Configuration d` is an
increasing cascade of measurable maps within `ShiftEquivalent` whose union `E x y ↔ ∃ m, f m x = f m y`
has index at most `C` in `ShiftEquivalent` on `X`, then `ShiftEquivalent` on `X` Borel-reduces
to `TailEquivalent`. -/
lemma finite_index_cascade_reduces {d C : ℕ} (X : Set (Configuration d))
    (hX_meas : MeasurableSet X)
    (hX_inv : ∀ x y : Configuration d, x ∈ X → ShiftEquivalent x y → y ∈ X)
    (f : ℕ → Configuration d → Configuration d)
    (hf_meas : ∀ m : ℕ, Measurable (f m))
    (hf_shift : ∀ (m : ℕ) (x : Configuration d), x ∈ X → ShiftEquivalent x (f m x))
    (hf_mono : ∀ (m : ℕ) (x y : Configuration d), x ∈ X → y ∈ X →
      f m x = f m y → f (m + 1) x = f (m + 1) y)
    (hIndex : ∀ u : Fin (C + 1) → Configuration d,
      (∀ i : Fin (C + 1), u i ∈ X) →
      (∀ i j : Fin (C + 1), ShiftEquivalent (u i) (u j)) →
      ∃ i j : Fin (C + 1), i < j ∧ ∃ m : ℕ, f m (u i) = f m (u j)) :
    ∃ F : Configuration d → (ℕ → ℕ → Bool), Measurable F ∧
      ∀ x y : Configuration d, x ∈ X → y ∈ X →
        (ShiftEquivalent x y ↔ TailEquivalent (F x) (F y)) := by
  rcases exists_surjective_nat (Fin d → ℕ) with ⟨eVec, heVec⟩
  -- Sub-equivalence relation `E x y := ∃ m, f m x = f m y`
  have hE_refl : ∀ x : Configuration d, ∃ m : ℕ, f m x = f m x := fun _ => ⟨0, rfl⟩
  have hE_symm : ∀ {x y : Configuration d}, (∃ m : ℕ, f m x = f m y) → (∃ m : ℕ, f m y = f m x) := by
    rintro x y ⟨m, hm⟩; exact ⟨m, hm.symm⟩
  have hE_le : ∀ {m n : ℕ} {x y : Configuration d}, x ∈ X → y ∈ X → m ≤ n →
      f m x = f m y → f n x = f n y := by
    intro m n x y hx hy hmn hfm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction t with
    | zero => simpa using hfm
    | succ t ih =>
      have := hf_mono (m + t) x y hx hy (ih (Nat.le_add_right m t))
      simpa [add_assoc] using this
  have hE_trans : ∀ {x y z : Configuration d}, x ∈ X → y ∈ X → z ∈ X →
      (∃ m : ℕ, f m x = f m y) → (∃ m : ℕ, f m y = f m z) → (∃ m : ℕ, f m x = f m z) := by
    rintro x y z hx hy hz ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
    refine ⟨max m₁ m₂, ?_⟩
    exact (hE_le hx hy (le_max_left m₁ m₂) h₁).trans (hE_le hy hz (le_max_right m₁ m₂) h₂)
  have hE_sub : ∀ {x y : Configuration d}, x ∈ X → y ∈ X →
      (∃ m : ℕ, f m x = f m y) → ShiftEquivalent x y := by
    rintro x y hx hy ⟨m, hm⟩
    have h1 := hf_shift m x hx
    have h2 := hf_shift m y hy
    rw [← hm] at h2
    exact shiftEquivalent_trans h1 (shiftEquivalent_symm h2)
  -- Dense `E`-classes `B ⊆ X`
  let B : Set (Configuration d) :=
    {x : Configuration d | x ∈ X ∧ ∀ na : ℕ, ∃ nb : ℕ, ∃ m : ℕ,
      f m (fun k => x (k + (eVec na + eVec nb))) = f m x}
  have hB_meas : MeasurableSet B := by
    have hset : B = X ∩ ⋂ na : ℕ, ⋃ nb : ℕ, ⋃ m : ℕ,
        {x : Configuration d | f m (fun k => x (k + (eVec na + eVec nb))) = f m x} := by
      ext x
      simp [B]
    rw [hset]
    exact hX_meas.inter (MeasurableSet.iInter (fun na => MeasurableSet.iUnion (fun nb =>
      MeasurableSet.iUnion (fun m =>
        measurableSet_cfgEq ((hf_meas m).comp (measurable_shift (eVec na + eVec nb))) (hf_meas m)))))
  -- `B` is `E`-invariant on `X`
  have hB_Einv : ∀ {x y : Configuration d}, x ∈ B → y ∈ X → (∃ m : ℕ, f m x = f m y) → y ∈ B := by
    intro x y hxB hyX hxyE
    have hxX : x ∈ X := hxB.1
    rcases hE_sub hxX hyX hxyE with ⟨u, v, huv⟩
    refine ⟨hyX, fun na => ?_⟩
    let a := eVec na
    let w : Fin d → ℕ := fun i => max (a i) (v i) - v i
    have hvw_ge : ∀ i : Fin d, a i ≤ (v + w) i := by
      intro i; dsimp [w]; omega
    rcases heVec (u + w) with ⟨na', hna'⟩
    rcases hxB.2 na' with ⟨nb', m₁, hm₁⟩
    let b' := eVec nb'
    let b : Fin d → ℕ := (v + w - a) + b'
    rcases heVec b with ⟨nb, hnb⟩
    have hab_eq : a + eVec nb = v + w + b' := by
      rw [hnb]
      funext i
      have hge : a i ≤ v i + w i := hvw_ge i
      dsimp [b]; omega
    have hshift_eq : (fun k => y (k + (a + eVec nb))) = (fun k => x (k + (eVec na' + b'))) := by
      rw [hab_eq, hna']
      funext k
      calc y (k + (v + w + b'))
          = y ((k + w + b') + v) := by congr 1; funext j; dsimp; omega
        _ = x ((k + w + b') + u) := (huv (k + w + b')).symm
        _ = x (k + (u + w + b')) := by congr 1; funext j; dsimp; omega
    have hyshiftX : (fun k => y (k + (a + eVec nb))) ∈ X :=
      hX_inv y _ hyX ⟨a + eVec nb, 0, fun k => by simp⟩
    have h1 : ∃ m : ℕ, f m (fun k => y (k + (a + eVec nb))) = f m x :=
      ⟨m₁, by rw [hshift_eq]; exact hm₁⟩
    rcases hE_trans hyshiftX hxX hyX h1 hxyE with ⟨m, hm⟩
    exact ⟨nb, m, hm⟩
  -- Forward-reachability of any `y ∈ B` from any `x ∈ [y]_ShiftEquivalent`
  have hB_reach : ∀ {x y : Configuration d}, x ∈ X → y ∈ B → ShiftEquivalent x y →
      ∃ nc : ℕ, (fun k => x (k + eVec nc)) ∈ B ∧
        ∃ m : ℕ, f m (fun k => x (k + eVec nc)) = f m y := by
    intro x y hxX hyB ⟨u, v, huv⟩
    rcases heVec v with ⟨nv, hnv⟩
    rcases hyB.2 nv with ⟨nb, m, hm⟩
    rcases heVec (u + eVec nb) with ⟨nc, hnc⟩
    have hshift_eq : (fun k => x (k + eVec nc)) = (fun k => y (k + (eVec nv + eVec nb))) := by
      rw [hnc, hnv]
      funext k
      calc x (k + (u + eVec nb))
          = x ((k + eVec nb) + u) := by congr 1; funext j; dsimp; omega
        _ = y ((k + eVec nb) + v) := huv (k + eVec nb)
        _ = y (k + (v + eVec nb)) := by congr 1; funext j; dsimp; omega
    have hx_nc_B : (fun k => x (k + eVec nc)) ∈ B := by
      apply hB_Einv hyB (hX_inv x _ hxX ⟨eVec nc, 0, fun k => by simp⟩)
      exact ⟨m, by rw [hshift_eq]; exact hm.symm⟩
    exact ⟨nc, hx_nc_B, m, by rw [hshift_eq]; exact hm⟩
  -- Every `x ∈ X` has at least one forward shift in `B` (pigeonhole on `C + 1` steps)
  have hB_nonempty : ∀ x : Configuration d, x ∈ X → ∃ nc : ℕ, (fun k => x (k + eVec nc)) ∈ B := by
    intro x hxX
    by_contra hnone
    push Not at hnone
    -- Inductively build `w : ℕ → (Fin d → ℕ)` such that `(fun k => x (k + w r))` are pairwise `¬ E`
    have hstep : ∀ w : Fin d → ℕ, ∃ a : Fin d → ℕ, ∀ b : Fin d → ℕ, ∀ m : ℕ,
        f m (fun k => x (k + (w + a + b))) ≠ f m (fun k => x (k + w)) := by
      intro w
      rcases heVec w with ⟨nw, hnw⟩
      have hnotB : (fun k => x (k + w)) ∉ B := by rw [← hnw]; exact hnone nw
      have hwX : (fun k => x (k + w)) ∈ X := hX_inv x _ hxX ⟨w, 0, fun k => by simp⟩
      have hnot : ¬ ∀ na : ℕ, ∃ nb : ℕ, ∃ m : ℕ,
          f m (fun k => x (k + (eVec na + eVec nb) + w)) = f m (fun k => x (k + w)) := by
        intro hall
        exact hnotB ⟨hwX, hall⟩
      push Not at hnot
      rcases hnot with ⟨na, hna⟩
      refine ⟨eVec na, fun b m => ?_⟩
      rcases heVec b with ⟨nb, rfl⟩
      have := hna nb m
      simpa [add_assoc, add_comm, add_left_comm] using this
    choose stepA hstepA using hstep
    let wSeq : ℕ → (Fin d → ℕ) := fun r => Nat.rec 0 (fun _ cur => cur + stepA cur) r
    have hw_add : ∀ r t : ℕ, ∃ b : Fin d → ℕ, wSeq (r + 1 + t) = wSeq r + stepA (wSeq r) + b := by
      intro r t
      induction t with
      | zero => exact ⟨0, by simp [wSeq]⟩
      | succ t ih =>
        rcases ih with ⟨b, hb⟩
        refine ⟨b + stepA (wSeq (r + 1 + t)), ?_⟩
        calc wSeq (r + 1 + (t + 1))
            = wSeq (r + 1 + t) + stepA (wSeq (r + 1 + t)) := rfl
          _ = wSeq r + stepA (wSeq r) + (b + stepA (wSeq (r + 1 + t))) := by
              rw [hb, add_assoc]
    let pts : Fin (C + 1) → Configuration d := fun i => fun k => x (k + wSeq i.val)
    have hptsX : ∀ i : Fin (C + 1), pts i ∈ X := fun i =>
      hX_inv x _ hxX ⟨wSeq i.val, 0, fun k => by simp [pts]⟩
    have hptsEq : ∀ i j : Fin (C + 1), ShiftEquivalent (pts i) (pts j) := fun i j =>
      ⟨wSeq j.val, wSeq i.val, fun k => by dsimp [pts]; congr 1; abel⟩
    rcases hIndex pts hptsX hptsEq with ⟨i, j, hij, m, hfm⟩
    obtain ⟨t, ht⟩ : ∃ t : ℕ, j.val = i.val + 1 + t := ⟨j.val - (i.val + 1), by omega⟩
    rcases hw_add i.val t with ⟨b, hb⟩
    have hcontra := hstepA (wSeq i.val) b m
    have hj_eq : pts j = (fun k => x (k + (wSeq i.val + stepA (wSeq i.val) + b))) := by
      dsimp [pts]; rw [ht, hb]
    rw [← hj_eq] at hcontra
    exact hcontra hfm.symm
  -- Build inductively `(C + 1)` measurable selectors `phi : ℕ → Configuration d → Configuration d`
  -- and measurable existence predicates `hasNext : ℕ → Set (Configuration d)`
  let phiVec : ∀ r : ℕ, Fin r → (Configuration d → Configuration d) :=
    fun r => Nat.rec (fun i => Fin.elim0 i)
      (fun r prev =>
        let cand : ℕ → Configuration d → Prop := fun nc x =>
          (fun k => x (k + eVec nc)) ∈ B ∧
          ∀ i : Fin r, ∀ m : ℕ, f m (prev i x) ≠ f m (fun k => x (k + eVec nc))
        let nextPhi : Configuration d → Configuration d := fun x =>
          let idx := if h : ∃ nc : ℕ, cand nc x then Nat.find h else 0
          fun k => x (k + eVec idx)
        Fin.snoc prev nextPhi) r
  have hphi_meas : ∀ (r : ℕ) (i : Fin r), Measurable (phiVec r i) := by
    intro r
    induction r with
    | zero => intro i; exact Fin.elim0 i
    | succ r ih =>
      have hcand_meas : ∀ nc : ℕ, MeasurableSet {x : Configuration d |
          (fun k => x (k + eVec nc)) ∈ B ∧
          ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))} := by
        intro nc
        have h1 : MeasurableSet {x : Configuration d | (fun k => x (k + eVec nc)) ∈ B} :=
          measurable_shift (eVec nc) hB_meas
        have h2 : MeasurableSet {x : Configuration d |
            ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))} := by
          have hset : {x : Configuration d |
              ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))} =
              ⋂ i : Fin r, ⋂ m : ℕ,
                {x : Configuration d | f m (phiVec r i x) = f m (fun k => x (k + eVec nc))}ᶜ := by
            ext x; simp
          rw [hset]
          exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun m =>
            (measurableSet_cfgEq ((hf_meas m).comp (ih i))
              ((hf_meas m).comp (measurable_shift (eVec nc)))).compl))
        exact h1.inter h2
      have hidx_meas := measurable_natFind _ hcand_meas
      have hnext_meas : Measurable (phiVec (r + 1) (Fin.last r)) := by
        have hlast : phiVec (r + 1) (Fin.last r) = (fun x : Configuration d =>
            let idx := if h : ∃ nc : ℕ,
                (fun k => x (k + eVec nc)) ∈ B ∧
                ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))
              then Nat.find h else 0
            fun k => x (k + eVec idx)) := by
          dsimp [phiVec]; simp
        rw [hlast, measurable_pi_iff]
        intro k
        apply measurable_of_levelSets
        intro b
        have hset : {x : Configuration d |
            x (k + eVec (if h : ∃ nc : ℕ,
                (fun k => x (k + eVec nc)) ∈ B ∧
                ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))
              then Nat.find h else 0)) = b} =
            ⋃ n : ℕ, ({x : Configuration d |
              (if h : ∃ nc : ℕ,
                  (fun k => x (k + eVec nc)) ∈ B ∧
                  ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))
                then Nat.find h else 0) = n} ∩
              {x : Configuration d | x (k + eVec n) = b}) := by
          ext x
          simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun hb => ⟨_, rfl, hb⟩, fun ⟨n, hn, hb⟩ => hn ▸ hb⟩
        rw [hset]
        exact MeasurableSet.iUnion (fun n =>
          (measurableSet_eq_countable hidx_meas measurable_const).inter
            (measurableSet_eq_countable (measurable_pi_apply (k + eVec n)) measurable_const))
      intro i
      refine Fin.lastCases hnext_meas (fun i0 => ?_) i
      have hcast : phiVec (r + 1) (Fin.castSucc i0) = phiVec r i0 := by
        dsimp [phiVec]; simp
      rw [hcast]
      exact ih i0
  -- Note `phiVec` compatibility: for `i : Fin r`, `phiVec (r + 1) (Fin.castSucc i) = phiVec r i`
  let hasAtLeast : ℕ → Set (Configuration d) := fun r =>
    {x : Configuration d | x ∈ X ∧ ∃ u : Fin r → Configuration d,
      (∀ i : Fin r, u i ∈ B ∧ ShiftEquivalent x (u i)) ∧
      (∀ i j : Fin r, i ≠ j → ∀ m : ℕ, f m (u i) ≠ f m (u j))}
  -- Express `hasAtLeast r` constructively via `phiVec`:
  let canStep : ℕ → Set (Configuration d) := fun r =>
    {x : Configuration d | x ∈ X ∧ ∃ nc : ℕ,
      (fun k => x (k + eVec nc)) ∈ B ∧
      ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))}
  have hcanStep_meas : ∀ r : ℕ, MeasurableSet (canStep r) := by
    intro r
    have hset : canStep r = X ∩ ⋃ nc : ℕ,
        ({x : Configuration d | (fun k => x (k + eVec nc)) ∈ B} ∩
          ⋂ i : Fin r, ⋂ m : ℕ,
            {x : Configuration d | f m (phiVec r i x) = f m (fun k => x (k + eVec nc))}ᶜ) := by
      ext x; simp [canStep]
    rw [hset]
    exact hX_meas.inter (MeasurableSet.iUnion (fun nc =>
      (measurable_shift (eVec nc) hB_meas).inter
        (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun m =>
          (measurableSet_cfgEq ((hf_meas m).comp (hphi_meas r i))
            ((hf_meas m).comp (measurable_shift (eVec nc)))).compl)))))
  -- Key inductive equivalence: `hasAtLeast (r + 1) = hasAtLeast r ∩ canStep r`, and on `hasAtLeast r`,
  -- `phiVec r · x` gives `r` pairwise `¬ E`-related elements of `B ∩ [x]_ShiftEquivalent`!
  have hphi_spec : ∀ r : ℕ,
      (∀ x : Configuration d, x ∈ hasAtLeast r →
        (∀ i : Fin r, phiVec r i x ∈ B ∧ ShiftEquivalent x (phiVec r i x)) ∧
        (∀ i j : Fin r, i ≠ j → ∀ m : ℕ, f m (phiVec r i x) ≠ f m (phiVec r j x))) ∧
      hasAtLeast (r + 1) = hasAtLeast r ∩ canStep r := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
      ext x
      simp only [hasAtLeast, canStep, Set.mem_inter_iff, Set.mem_ofPred]
      constructor
      · rintro ⟨hxX, u, huB, _⟩
        refine ⟨⟨hxX, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, hxX, ?_⟩
        rcases hB_reach hxX (huB 0).1 (huB 0).2 with ⟨nc, hnc, _⟩
        exact ⟨nc, hnc, fun i => Fin.elim0 i⟩
      · rintro ⟨_, hxX, nc, hnc, _⟩
        refine ⟨hxX, fun _ => fun k => x (k + eVec nc),
          fun _ => ⟨hnc, ⟨eVec nc, 0, fun k => by simp⟩⟩,
          fun i j hij => False.elim (hij (Fin.ext (by omega)))⟩
    | succ r ih =>
      rcases ih with ⟨hprev, heq_prev⟩
      have hcur : ∀ x : Configuration d, x ∈ hasAtLeast (r + 1) →
          (∀ i : Fin (r + 1), phiVec (r + 1) i x ∈ B ∧ ShiftEquivalent x (phiVec (r + 1) i x)) ∧
          (∀ i j : Fin (r + 1), i ≠ j → ∀ m : ℕ,
            f m (phiVec (r + 1) i x) ≠ f m (phiVec (r + 1) j x)) := by
        intro x hx
        rw [heq_prev] at hx
        rcases hx with ⟨hxr, _, hex_nc⟩
        rcases hprev x hxr with ⟨hpB, hpNe⟩
        let idxCur : ℕ := if h : ∃ nc : ℕ,
            (fun k => x (k + eVec nc)) ∈ B ∧
            ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))
          then Nat.find h else 0
        have hlast_eq : phiVec (r + 1) (Fin.last r) x =
            (fun k => x (k + eVec idxCur)) := by
          dsimp [phiVec, idxCur]; simp
        rcases natFindDite_spec (P := fun nc =>
            (fun k => x (k + eVec nc)) ∈ B ∧
            ∀ i : Fin r, ∀ m : ℕ, f m (phiVec r i x) ≠ f m (fun k => x (k + eVec nc))) hex_nc with
          ⟨hlastB, hlastNe⟩
        have hcast_eq : ∀ i0 : Fin r, phiVec (r + 1) (Fin.castSucc i0) x = phiVec r i0 x := by
          intro i0; dsimp [phiVec]; simp
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i0 => ?_) i
          · rw [hlast_eq]
            exact ⟨hlastB, ⟨eVec idxCur, 0, fun k => by simp⟩⟩
          · rw [hcast_eq i0]
            exact hpB i0
        · intro i
          refine Fin.lastCases ?_ (fun i0 => ?_) i
          · intro j
            refine Fin.lastCases ?_ (fun j0 => ?_) j
            · intro hij; exact False.elim (hij rfl)
            · intro _ m
              rw [hlast_eq, hcast_eq j0]
              exact fun heq => hlastNe j0 m heq.symm
          · intro j
            refine Fin.lastCases ?_ (fun j0 => ?_) j
            · intro _ m
              rw [hcast_eq i0, hlast_eq]
              exact hlastNe i0 m
            · intro hij m
              rw [hcast_eq i0, hcast_eq j0]
              exact hpNe i0 j0 (fun h => hij (by rw [h])) m
      refine ⟨hcur, ?_⟩
      ext x
      simp only [Set.mem_inter_iff]
      constructor
      · intro hx2
        rcases hx2 with ⟨hxX, u, huB, huNe⟩
        have hx1 : x ∈ hasAtLeast (r + 1) :=
          ⟨hxX, fun i => u (Fin.castSucc i), fun i => huB (Fin.castSucc i),
            fun i j hij => huNe (Fin.castSucc i) (Fin.castSucc j) (by simpa using hij)⟩
        refine ⟨hx1, hxX, ?_⟩
        rcases hcur x hx1 with ⟨hcurB, _⟩
        -- Pigeonhole: among the `r + 2` pairwise `¬ E` points `u`, at least one is `¬ E` to all `r + 1` points `phiVec (r + 1) · x`
        have hex_u : ∃ t : Fin (r + 2), ∀ i : Fin (r + 1), ∀ m : ℕ,
            f m (phiVec (r + 1) i x) ≠ f m (u t) := by
          by_contra hall
          push Not at hall
          choose gIdx gM hgEq using hall
          have hinj : Function.Injective gIdx := by
            intro t₁ t₂ ht
            by_contra hne
            have h1 : ∃ m : ℕ, f m (u t₁) = f m (phiVec (r + 1) (gIdx t₁) x) :=
              ⟨gM t₁, (hgEq t₁).symm⟩
            have h2 : ∃ m : ℕ, f m (phiVec (r + 1) (gIdx t₁) x) = f m (u t₂) :=
              ⟨gM t₂, ht ▸ hgEq t₂⟩
            rcases hE_trans (huB t₁).1.1 (hcurB (gIdx t₁)).1.1 (huB t₂).1.1 h1 h2 with ⟨m, hm⟩
            exact huNe t₁ t₂ hne m hm
          have hcard := Fintype.card_le_of_injective gIdx hinj
          simp at hcard
        rcases hex_u with ⟨t, ht⟩
        rcases hB_reach hxX (huB t).1 (huB t).2 with ⟨nc, hncB, m0, hm0⟩
        refine ⟨nc, hncB, fun i m hfm => ?_⟩
        rcases hE_trans (hcurB i).1.1 hncB.1 (huB t).1.1 ⟨m, hfm⟩ ⟨m0, hm0⟩ with ⟨m', hm'⟩
        exact ht i m' hm'
      · rintro ⟨hx1, _, nc, hncB, hncNe⟩
        rcases hcur x hx1 with ⟨hcurB, hcurNe⟩
        refine ⟨hx1.1, Fin.snoc (fun i => phiVec (r + 1) i x) (fun k => x (k + eVec nc)), ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i0 => ?_) i
          · simpa using ⟨hncB, ⟨eVec nc, 0, fun k => by simp⟩⟩
          · simpa using hcurB i0
        · intro i
          refine Fin.lastCases ?_ (fun i0 => ?_) i
          · intro j
            refine Fin.lastCases ?_ (fun j0 => ?_) j
            · intro hij; exact False.elim (hij rfl)
            · intro _ m; simpa using fun heq => hncNe j0 m heq.symm
          · intro j
            refine Fin.lastCases ?_ (fun j0 => ?_) j
            · intro _ m; simpa using hncNe i0 m
            · intro hij m; simpa using hcurNe i0 j0 (fun h => hij (by rw [h])) m
  have hhas_meas : ∀ r : ℕ, MeasurableSet (hasAtLeast r) := by
    intro r
    induction r with
    | zero =>
      have : hasAtLeast 0 = X := by
        ext x
        simp only [hasAtLeast, Set.mem_ofPred, and_iff_left_iff_imp]
        intro _
        exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      rw [this]; exact hX_meas
    | succ r ih =>
      rw [(hphi_spec r).2]
      exact ih.inter (hcanStep_meas r)
  have hhas_inv : ∀ (r : ℕ) (x y : Configuration d),
      x ∈ hasAtLeast r → ShiftEquivalent x y → y ∈ hasAtLeast r := by
    intro r x y ⟨hxX, u, huB, huNe⟩ hxy
    exact ⟨hX_inv x y hxX hxy, u,
      fun i => ⟨(huB i).1, shiftEquivalent_trans (shiftEquivalent_symm hxy) (huB i).2⟩, huNe⟩
  -- Partition `X` into `X_part k := hasAtLeast (k + 1) \ hasAtLeast (k + 2)` for `k < C`
  let Xpart : ℕ → Set (Configuration d) := fun k =>
    if k < C then hasAtLeast (k + 1) \ hasAtLeast (k + 2) else ∅
  have hX_union : X = ⋃ k : ℕ, Xpart k := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hxX
      have hx1 : x ∈ hasAtLeast 1 := by
        rcases hB_nonempty x hxX with ⟨nc, hnc⟩
        exact ⟨hxX, fun _ => fun k => x (k + eVec nc),
          fun _ => ⟨hnc, ⟨eVec nc, 0, fun k => by simp⟩⟩,
          fun i j hij => False.elim (hij (Fin.ext (by omega)))⟩
      have hxNotC1 : x ∉ hasAtLeast (C + 1) := by
        rintro ⟨_, u, huB, huNe⟩
        rcases hIndex u (fun i => (huB i).1.1)
          (fun i j => shiftEquivalent_trans (shiftEquivalent_symm (huB i).2) (huB j).2) with
          ⟨i, j, hij, m, hfm⟩
        exact huNe i j (ne_of_lt hij) m hfm
      have hex_drop : ∃ k : ℕ, k < C ∧ x ∈ hasAtLeast (k + 1) ∧ x ∉ hasAtLeast (k + 2) := by
        by_contra hnodrop
        push Not at hnodrop
        have hall : ∀ k : ℕ, k ≤ C → x ∈ hasAtLeast (k + 1) := by
          intro k hk
          induction k with
          | zero => exact hx1
          | succ k ih =>
            have hklt : k < C := Nat.lt_of_succ_le hk
            exact hnodrop k hklt (ih (Nat.le_of_lt hklt))
        exact hxNotC1 (hall C le_rfl)
      rcases hex_drop with ⟨k, hkC, hk1, hk2⟩
      exact ⟨k, by simp [Xpart, hkC, hk1, hk2]⟩
    · rintro ⟨k, hk⟩
      by_cases hkC : k < C
      · simp only [Xpart, hkC, ite_true, Set.mem_sdiff] at hk
        exact hk.1.1
      · simp [Xpart, hkC] at hk
  -- On each `Xpart k0` (`r = k0 + 1`), `ShiftEquivalent` reduces to `TailEquivalent` via `hypersmooth_iff_tailEquivalent`
  have hpart_red : ∀ k0 : ℕ, ∃ Fk : Configuration d → (ℕ → ℕ → Bool), Measurable Fk ∧
      ∀ x y : Configuration d, x ∈ Xpart k0 → y ∈ Xpart k0 →
        (ShiftEquivalent x y ↔ TailEquivalent (Fk x) (Fk y)) := by
    intro k0
    let r := k0 + 1
    -- Encode a configuration `Configuration d` into `ℕ → Bool` via `eVec`, and then encode the
    -- `r`-tuple `fun i : Fin r => fun n => f m (phiVec r i x) (eVec n)` via prefix histograms!
    let HistIdx := Σ M : ℕ, (Fin M → Bool) × Fin (r + 1)
    rcases exists_surjective_nat HistIdx with ⟨decHist, hdecHist⟩
    let gm : ℕ → Configuration d → (ℕ → Bool) := fun m x q =>
      let h := decHist q
      let M := h.1
      let pat := h.2.1
      let cnt := h.2.2
      decide ((Finset.univ.filter (fun i : Fin r =>
        (fun j : Fin M => f m (phiVec r i x) (eVec j.val)) = pat)).card = cnt.val)
    have hgm_meas : ∀ m : ℕ, Measurable (gm m) := by
      intro m
      rw [measurable_pi_iff]
      intro q
      dsimp only [gm]
      set h := decHist q
      set M := h.1
      set pat := h.2.1
      set cnt := h.2.2
      -- Package the finite `Fin r × Fin M → Bool` query measurably:
      let bitMat : Configuration d → (Fin r × Fin M → Bool) :=
        fun x p => f m (phiVec r p.1 x) (eVec p.2.val)
      have hbitMat_meas : Measurable bitMat := by
        rw [measurable_pi_iff]
        intro p
        exact (measurable_pi_apply (eVec p.2.val)).comp ((hf_meas m).comp (hphi_meas r p.1))
      let evalCard : (Fin r × Fin M → Bool) → Bool := fun mat =>
        decide ((Finset.univ.filter (fun i : Fin r => (fun j : Fin M => mat (i, j)) = pat)).card =
          cnt.val)
      exact (Measurable.of_discrete (f := evalCard)).comp hbitMat_meas
    -- Helper: `gm m x = gm m y ↔ ∃ π : Perm (Fin r), ∀ i, f m (phiVec r i x) = f m (phiVec r (π i) y)`
    have hgm_iff : ∀ (m : ℕ) (x y : Configuration d),
        gm m x = gm m y ↔
        ∃ π : Equiv.Perm (Fin r), ∀ i : Fin r, f m (phiVec r i x) = f m (phiVec r (π i) y) := by
      intro m x y
      let sx : Fin r → (ℕ → Bool) := fun i n => f m (phiVec r i x) (eVec n)
      let sy : Fin r → (ℕ → Bool) := fun i n => f m (phiVec r i y) (eVec n)
      have hseq_iff : (∃ π : Equiv.Perm (Fin r), ∀ i : Fin r, sx i = sy (π i)) ↔
          (∃ π : Equiv.Perm (Fin r), ∀ i : Fin r, f m (phiVec r i x) = f m (phiVec r (π i) y)) := by
        refine exists_congr (fun π => forall_congr' (fun i => ?_))
        constructor
        · intro hs
          funext k
          rcases heVec k with ⟨n, rfl⟩
          exact congr_fun hs n
        · intro hf'
          funext n
          exact congr_fun hf' (eVec n)
      rw [← hseq_iff, exists_perm_seq_iff_prefix_counts]
      constructor
      · intro hgm M pat
        let cVal := (Finset.univ.filter (fun i : Fin r => (fun j : Fin M => sx i j.val) = pat)).card
        have hcLt : cVal < r + 1 := Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
        rcases hdecHist ⟨M, (pat, ⟨cVal, hcLt⟩)⟩ with ⟨q0, hq0⟩
        have hqx : gm m x q0 = true := by
          dsimp only [gm]; rw [hq0]; simp [cVal, sx]
        have hqy : gm m y q0 = true := by rw [← hgm]; exact hqx
        dsimp only [gm] at hqy; rw [hq0] at hqy
        simp only [decide_eq_true_eq] at hqy
        exact hqy.symm
      · intro hcnt
        funext q
        dsimp only [gm]
        set h := decHist q
        have := hcnt h.1 h.2.1
        dsimp only [sx, sy] at this
        rw [this]
    -- Apply `hypersmooth_iff_tailEquivalent` on `Xpart k0`
    apply (hypersmooth_iff_tailEquivalent (Xpart k0)).mpr
    refine ⟨gm, hgm_meas, ?_, ?_⟩
    · intro m x y hx hy hgm_eq
      by_cases hkC : k0 < C
      · simp only [Xpart, hkC, ite_true, Set.mem_sdiff] at hx hy
        rcases (hphi_spec r).1 x hx.1 with ⟨hbx, _⟩
        rcases (hphi_spec r).1 y hy.1 with ⟨hby, _⟩
        rcases (hgm_iff m x y).mp hgm_eq with ⟨π, hπ⟩
        exact (hgm_iff (m + 1) x y).mpr ⟨π, fun i =>
          hf_mono m _ _ (hbx i).1.1 (hby (π i)).1.1 (hπ i)⟩
      · simp [Xpart, hkC] at hx
    · intro x y hx hy
      by_cases hkC : k0 < C
      · simp only [Xpart, hkC, ite_true, Set.mem_sdiff] at hx hy
        rcases (hphi_spec r).1 x hx.1 with ⟨hbx, hnex⟩
        rcases (hphi_spec r).1 y hy.1 with ⟨hby, hney⟩
        constructor
        · intro hxy
          -- For each `i : Fin r`, `phiVec r i x` must be `E`-equivalent to some `phiVec r (α i) y`,
          -- otherwise `y ∈ hasAtLeast (r + 1)` contradicting `hy.2`!
          have hex_match : ∀ i : Fin r, ∃ j : Fin r, ∃ m : ℕ,
              f m (phiVec r i x) = f m (phiVec r j y) := by
            intro i
            by_contra hno
            push Not at hno
            have hy_step : y ∈ canStep r := by
              refine ⟨hy.1.1, ?_⟩
              rcases hB_reach hy.1.1 (hbx i).1
                (shiftEquivalent_trans (shiftEquivalent_symm hxy) (hbx i).2) with ⟨nc, hncB, m0, hm0⟩
              refine ⟨nc, hncB, fun j m hfm => ?_⟩
              rcases hE_trans (hby j).1.1 hncB.1 (hbx i).1.1 ⟨m, hfm⟩ ⟨m0, hm0⟩ with ⟨m', hm'⟩
              exact hno j m' hm'.symm
            have hy_next : y ∈ hasAtLeast (r + 1) := by
              rw [(hphi_spec r).2]; exact ⟨hy.1, hy_step⟩
            exact hy.2 hy_next
          choose α mα hmα using hex_match
          have hinj : Function.Injective α := by
            intro i₁ i₂ hα
            by_contra hne
            have h1 : ∃ m : ℕ, f m (phiVec r i₁ x) = f m (phiVec r (α i₁) y) := ⟨mα i₁, hmα i₁⟩
            have h2 : ∃ m : ℕ, f m (phiVec r (α i₁) y) = f m (phiVec r i₂ x) :=
              ⟨mα i₂, hα ▸ (hmα i₂).symm⟩
            rcases hE_trans (hbx i₁).1.1 (hby (α i₁)).1.1 (hbx i₂).1.1 h1 h2 with ⟨m', hm'⟩
            exact hnex i₁ i₂ hne m' hm'
          let π : Equiv.Perm (Fin r) := Equiv.ofBijective α (Finite.injective_iff_bijective.mp hinj)
          let M : ℕ := Finset.univ.sup mα
          refine ⟨M, (hgm_iff M x y).mpr ⟨π, fun i => ?_⟩⟩
          exact hE_le (hbx i).1.1 (hby (α i)).1.1
            (Finset.le_sup (f := mα) (Finset.mem_univ i)) (hmα i)
        · rintro ⟨m, hgm_eq⟩
          rcases (hgm_iff m x y).mp hgm_eq with ⟨π, hπ⟩
          have h0 : ∃ m' : ℕ, f m' (phiVec r ⟨0, Nat.succ_pos k0⟩ x) =
              f m' (phiVec r (π ⟨0, Nat.succ_pos k0⟩) y) :=
            ⟨m, hπ ⟨0, Nat.succ_pos k0⟩⟩
          have heq0 := hE_sub (hbx ⟨0, Nat.succ_pos k0⟩).1.1
            (hby (π ⟨0, Nat.succ_pos k0⟩)).1.1 h0
          exact shiftEquivalent_trans (hbx ⟨0, Nat.succ_pos k0⟩).2
            (shiftEquivalent_trans heq0 (shiftEquivalent_symm (hby (π ⟨0, Nat.succ_pos k0⟩)).2))
      · simp [Xpart, hkC] at hx
  rcases countable_invariant_union_reduces Xpart
    (fun k => by
      by_cases hkC : k < C
      · simpa [Xpart, hkC] using (hhas_meas (k + 1)).diff (hhas_meas (k + 2))
      · simp [Xpart, hkC])
    (fun k x y hx hxy => by
      by_cases hkC : k < C
      · simp only [Xpart, hkC, ite_true, Set.mem_sdiff] at hx ⊢
        exact ⟨hhas_inv (k + 1) x y hx.1 hxy,
          fun hy2 => hx.2 (hhas_inv (k + 2) y x hy2 (shiftEquivalent_symm hxy))⟩
      · simp [Xpart, hkC] at hx)
    hpart_red with ⟨F, hF_meas, hF_spec⟩
  exact ⟨F, hF_meas, fun x y hx hy => hF_spec x y (hX_union ▸ hx) (hX_union ▸ hy)⟩

/-! ### Section 4: Regular Borel marker sets, grid refinement, forward-cone cascade,
    and Borel graph-coloring criterion (Schneider Sections 4 and 5) -/

lemma shiftLe_refl {d : ℕ} (r : ℕ) (x : Configuration d) :
    ∃ a b : Fin d → ℕ, (∀ i : Fin d, a i ≤ r ∧ b i ≤ r) ∧
      ∀ k : Fin d → ℕ, x (k + a) = x (k + b) :=
  ⟨0, 0, fun _ => ⟨Nat.zero_le r, Nat.zero_le r⟩, fun _ => rfl⟩

lemma shiftLe_symm {d r : ℕ} {x y : Configuration d}
    (h : ∃ a b : Fin d → ℕ, (∀ i : Fin d, a i ≤ r ∧ b i ≤ r) ∧
      ∀ k : Fin d → ℕ, x (k + a) = y (k + b)) :
    ∃ a b : Fin d → ℕ, (∀ i : Fin d, a i ≤ r ∧ b i ≤ r) ∧
      ∀ k : Fin d → ℕ, y (k + a) = x (k + b) := by
  rcases h with ⟨a, b, hab, heq⟩
  exact ⟨b, a, fun i => ⟨(hab i).2, (hab i).1⟩, fun k => (heq k).symm⟩

lemma shiftLe_trans {d r₁ r₂ : ℕ} {x y z : Configuration d}
    (h₁ : ∃ a b : Fin d → ℕ, (∀ i : Fin d, a i ≤ r₁ ∧ b i ≤ r₁) ∧
      ∀ k : Fin d → ℕ, x (k + a) = y (k + b))
    (h₂ : ∃ c e : Fin d → ℕ, (∀ i : Fin d, c i ≤ r₂ ∧ e i ≤ r₂) ∧
      ∀ k : Fin d → ℕ, y (k + c) = z (k + e)) :
    ∃ a b : Fin d → ℕ, (∀ i : Fin d, a i ≤ r₁ + r₂ ∧ b i ≤ r₁ + r₂) ∧
      ∀ k : Fin d → ℕ, x (k + a) = z (k + b) := by
  rcases h₁ with ⟨a, b, hab, heq₁⟩
  rcases h₂ with ⟨c, e, hce, heq₂⟩
  refine ⟨a + c, b + e, fun i => ⟨Nat.add_le_add (hab i).1 (hce i).1,
    Nat.add_le_add (hab i).2 (hce i).2⟩, fun k => ?_⟩
  calc x (k + (a + c))
      = x ((k + c) + a) := by congr 1; funext j; dsimp; omega
    _ = y ((k + c) + b) := heq₁ (k + c)
    _ = y ((k + b) + c) := by congr 1; funext j; dsimp; omega
    _ = z ((k + b) + e) := heq₂ (k + b)
    _ = z (k + (b + e)) := by congr 1; funext j; dsimp; omega

/-- Open `p`-ball measurability and tail-invariance (Schneider Lemmas 5.1 and 5.2). -/
lemma openBall_measurable_and_finv {d p s : ℕ} (_hp : 1 ≤ p) (hps : p ≤ s)
    {X Z : Set (Configuration d)}
    (hX_meas : MeasurableSet X)
    (hX_inv : ∀ x y : Configuration d, x ∈ X → ShiftEquivalent x y → y ∈ X)
    (hZ_sub : Z ⊆ X)
    (hZ_meas : MeasurableSet Z)
    (hZ_finv : ∀ y y' : Configuration d, y ∈ X → y' ∈ X →
      (fun k => y (k + fun _ => s)) = (fun k => y' (k + fun _ => s)) → (y ∈ Z ↔ y' ∈ Z)) :
    let Ball : Set (Configuration d) :=
      {x : Configuration d | x ∈ X ∧ ∃ y ∈ Z, ∃ a b : Fin d → ℕ,
        (∀ i : Fin d, a i < p ∧ b i < p) ∧
        (fun k => x (k + a)) = (fun k => y (k + b))}
    MeasurableSet Ball ∧
    (∀ x x' : Configuration d, x ∈ X → x' ∈ X →
      (fun k => x (k + fun _ => s - p)) = (fun k => x' (k + fun _ => s - p)) →
      (x ∈ Ball ↔ x' ∈ Ball)) := by
  intro Ball
  let padFn : (Fin d → Fin p) → (Fin d → Fin p) → Configuration d → Configuration d :=
    fun a b x i =>
      if ∀ j : Fin d, (b j : ℕ) ≤ i j then
        x (i - (fun j => (b j : ℕ)) + (fun j => (a j : ℕ)))
      else false
  have hBall_eq : Ball = X ∩ ⋃ a : Fin d → Fin p, ⋃ b : Fin d → Fin p,
      {x : Configuration d | padFn a b x ∈ Z} := by
    ext x
    simp only [Ball, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hxX, y, hyZ, a0, b0, hab0, heq⟩
      let a : Fin d → Fin p := fun i => ⟨a0 i, (hab0 i).1⟩
      let b : Fin d → Fin p := fun i => ⟨b0 i, (hab0 i).2⟩
      refine ⟨hxX, a, b, ?_⟩
      have hpad_shift := padShift_shift_eq (fun j => (a j : ℕ)) (fun j => (b j : ℕ)) x
      have hpadX : padFn a b x ∈ X := by
        apply hX_inv x (padFn a b x) hxX
        refine ⟨fun j => (a j : ℕ), fun j => (b j : ℕ), fun k => ?_⟩
        exact (congr_fun hpad_shift k).symm
      have hs_eq : (fun k => padFn a b x (k + fun _ => s)) = (fun k => y (k + fun _ => s)) := by
        funext k
        have hbj : ∀ j : Fin d, (b j : ℕ) ≤ k j + s := fun j =>
          le_trans (le_trans (Nat.le_of_lt (b j).isLt) hps) (Nat.le_add_left s (k j))
        dsimp [padFn]
        rw [if_pos hbj]
        let sb : Fin d → ℕ := fun j => s - b0 j
        have hidx1 : ((k + (fun _ : Fin d => s)) - (fun j => (b j : ℕ))) + (fun j => (a j : ℕ)) =
            (k + sb) + a0 := by
          funext j
          have hle : b0 j ≤ s := le_trans (Nat.le_of_lt (hab0 j).2) hps
          dsimp [a, b, sb]; omega
        have hidx2 : (k + sb) + b0 = k + (fun _ : Fin d => s) := by
          funext j
          have hle : b0 j ≤ s := le_trans (Nat.le_of_lt (hab0 j).2) hps
          dsimp [sb]; omega
        rw [hidx1, congr_fun heq (k + sb), hidx2]
      exact (hZ_finv (padFn a b x) y hpadX (hZ_sub hyZ) hs_eq).mpr hyZ
    · rintro ⟨hxX, a, b, hpadZ⟩
      refine ⟨hxX, padFn a b x, hpadZ, fun i => (a i : ℕ), fun i => (b i : ℕ),
        fun i => ⟨(a i).isLt, (b i).isLt⟩, ?_⟩
      exact (padShift_shift_eq (fun j => (a j : ℕ)) (fun j => (b j : ℕ)) x).symm
  refine ⟨?_, ?_⟩
  · rw [hBall_eq]
    exact hX_meas.inter (MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun b =>
      measurable_padShift (fun j => (a j : ℕ)) (fun j => (b j : ℕ)) hZ_meas)))
  · intro x x' hxX hx'X htail
    rw [hBall_eq]
    simp only [Set.mem_inter_iff, hxX, hx'X, true_and, Set.mem_iUnion, Set.mem_ofPred]
    refine exists_congr (fun a => exists_congr (fun b => ?_))
    have hpadX : padFn a b x ∈ X :=
      hX_inv x (padFn a b x) hxX ⟨fun j => (a j : ℕ), fun j => (b j : ℕ),
        fun k => (congr_fun (padShift_shift_eq _ _ x) k).symm⟩
    have hpadX' : padFn a b x' ∈ X :=
      hX_inv x' (padFn a b x') hx'X ⟨fun j => (a j : ℕ), fun j => (b j : ℕ),
        fun k => (congr_fun (padShift_shift_eq _ _ x') k).symm⟩
    apply hZ_finv (padFn a b x) (padFn a b x') hpadX hpadX'
    funext k
    have hb_s : ∀ j : Fin d, (b j : ℕ) ≤ k j + s := fun j =>
      le_trans (le_trans (Nat.le_of_lt (b j).isLt) hps) (Nat.le_add_left s (k j))
    dsimp [padFn]
    rw [if_pos hb_s, if_pos hb_s]
    have hshift : ((k + fun _ : Fin d => s) - (fun j => (b j : ℕ))) + (fun j => (a j : ℕ)) =
        (k + fun j => p - (b j : ℕ) + (a j : ℕ)) + (fun _ => s - p) := by
      funext j
      have hbj : (b j : ℕ) < p := (b j).isLt
      dsimp
      omega
    rw [hshift]
    exact congr_fun htail (k + fun j => p - (b j : ℕ) + (a j : ℕ))

/-- Schneider Theorem 5.5(iii) (`thm:connection`): a measurable finite `K`-coloring of the
distance-`p` shift graph on `X ⊆ Free d` yields a measurable `(p, q)`-regular marker set in `X`. -/
lemma marker_of_finite_coloring {d p K : ℕ} (hp : 1 ≤ p)
    {X : Set (Configuration d)}
    (hX_meas : MeasurableSet X)
    (hX_inv : ∀ x y : Configuration d, x ∈ X → ShiftEquivalent x y → y ∈ X)
    (c₀ : Configuration d → Fin K)
    (hc₀_meas : Measurable c₀)
    (hc₀_col : ∀ x y : Configuration d, x ∈ X → y ∈ X →
      (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < p ∧ b i < p) ∧ a ≠ b ∧
        ∀ k : Fin d → ℕ, x (k + a) = y (k + b)) → c₀ x ≠ c₀ y) :
    ∃ (q : ℕ) (Y : Set (Configuration d)), 1 ≤ q ∧ Y ⊆ X ∧ MeasurableSet Y ∧
      (∀ y y' : Configuration d, y ∈ Y → y' ∈ Y →
        (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < p ∧ b i < p) ∧
          ∀ k : Fin d → ℕ, y (k + a) = y' (k + b)) →
        (fun k => y (k + fun _ => p)) = (fun k => y' (k + fun _ => p))) ∧
      (∀ x : Configuration d, x ∈ X →
        ∃ a : Fin d → ℕ, (∀ i : Fin d, a i < q) ∧ (fun k => x (k + a)) ∈ Y) := by
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨1, ∅, le_rfl, Set.empty_subset X, MeasurableSet.empty, ?_, ?_⟩
    · intro y _ hy; exact False.elim hy
    · intro x _; exact False.elim (Fin.elim0 (c₀ x))
  · have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK0
    let r : ℕ := (K + 1) * p
    let c : Configuration d → Fin K := fun x => c₀ (fun k => x (k + fun _ => r))
    have hc_meas : Measurable c := hc₀_meas.comp (measurable_shift (fun _ => r))
    have hc_col : ∀ x y : Configuration d, x ∈ X → y ∈ X →
        (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < p ∧ b i < p) ∧ a ≠ b ∧
          ∀ k : Fin d → ℕ, x (k + a) = y (k + b)) → c x ≠ c y := by
      intro x y hx hy ⟨a, b, hab, hne, heq⟩
      apply hc₀_col (fun k => x (k + fun _ => r)) (fun k => y (k + fun _ => r))
        (hX_inv x _ hx ⟨fun _ => r, 0, fun k => by simp⟩)
        (hX_inv y _ hy ⟨fun _ => r, 0, fun k => by simp⟩)
      refine ⟨a, b, hab, hne, fun k => ?_⟩
      calc x ((k + a) + fun _ => r)
          = x ((k + fun _ => r) + a) := by congr 1; funext i; dsimp; omega
        _ = y ((k + fun _ => r) + b) := heq (k + fun _ => r)
        _ = y ((k + b) + fun _ => r) := by congr 1; funext i; dsimp; omega
    let ballOf : Set (Configuration d) → Set (Configuration d) := fun Z =>
      {x : Configuration d | x ∈ X ∧ ∃ y ∈ Z, ∃ a b : Fin d → ℕ,
        (∀ i : Fin d, a i < p ∧ b i < p) ∧
        (fun k => x (k + a)) = (fun k => y (k + b))}
    let Yle : ℕ → Set (Configuration d) := fun k =>
      Nat.rec ∅ (fun j prev => prev ∪ ({x : Configuration d | x ∈ X ∧ (c x).val = j} \ ballOf prev)) k
    have hYle_props : ∀ k : ℕ, k ≤ K →
        Yle k ⊆ X ∧
        MeasurableSet (Yle k) ∧
        (∀ y y' : Configuration d, y ∈ X → y' ∈ X →
          (fun t => y (t + fun _ => (K + 1 - k) * p)) =
          (fun t => y' (t + fun _ => (K + 1 - k) * p)) → (y ∈ Yle k ↔ y' ∈ Yle k)) ∧
        (∀ y : Configuration d, y ∈ Yle k → (c y).val < k) ∧
        (∀ y y' : Configuration d, y ∈ Yle k → y' ∈ Yle k →
          (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < p ∧ b i < p) ∧
            ∀ t : Fin d → ℕ, y (t + a) = y' (t + b)) →
          (fun t => y (t + fun _ => p)) = (fun t => y' (t + fun _ => p))) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨Set.empty_subset X, MeasurableSet.empty, fun _ _ _ _ _ => Iff.rfl,
          fun _ hy => False.elim hy, fun _ _ hy => False.elim hy⟩
      | succ j ih =>
        intro hjK
        rcases ih (Nat.le_of_lt hjK) with ⟨hsub, hmeas, hfinv, hcolLt, hsparse⟩
        have hps : p ≤ (K + 1 - j) * p := by
          have : 1 ≤ K + 1 - j := by omega
          simpa using Nat.mul_le_mul_right p this
        rcases openBall_measurable_and_finv hp hps hX_meas hX_inv hsub hmeas hfinv with
          ⟨hB_meas, hB_finv⟩
        have hsub_eq : (K + 1 - j) * p - p = (K + 1 - (j + 1)) * p := by
          have : K + 1 - j = (K + 1 - (j + 1)) + 1 := by omega
          rw [this, Nat.add_mul, one_mul, Nat.add_sub_cancel]
        let Ycur : Set (Configuration d) :=
          {x : Configuration d | x ∈ X ∧ (c x).val = j} \ ballOf (Yle j)
        have hcj_meas : MeasurableSet {x : Configuration d | x ∈ X ∧ (c x).val = j} := by
          have hset : {x : Configuration d | x ∈ X ∧ (c x).val = j} =
              X ∩ {x : Configuration d | c x = ⟨j, hjK⟩} := by
            ext x; simp [Fin.ext_iff]
          rw [hset]
          exact hX_meas.inter (measurableSet_eq_countable hc_meas measurable_const)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases hx with hx0 | hx1
          · exact hsub hx0
          · exact hx1.1.1
        · exact hmeas.union (hcj_meas.diff hB_meas)
        · intro y y' hyX hy'X htail
          have hadd1 : (K + 1 - j) * p = p + (K + 1 - (j + 1)) * p := by
            have : K + 1 - j = 1 + (K + 1 - (j + 1)) := by omega
            rw [this, Nat.add_mul, one_mul]
          have htail_prev : (fun t => y (t + fun _ => (K + 1 - j) * p)) =
              (fun t => y' (t + fun _ => (K + 1 - j) * p)) := by
            funext t
            calc y (t + fun _ => (K + 1 - j) * p)
                = y ((t + fun _ => p) + fun _ => (K + 1 - (j + 1)) * p) := by
                    congr 1; funext i; dsimp; omega
              _ = y' ((t + fun _ => p) + fun _ => (K + 1 - (j + 1)) * p) :=
                    congr_fun htail (t + fun _ => p)
              _ = y' (t + fun _ => (K + 1 - j) * p) := by
                    congr 1; funext i; dsimp; omega
          have hr_eq : r = (j + 1) * p + (K + 1 - (j + 1)) * p := by
            dsimp [r]; rw [← Nat.add_mul]; congr 1; omega
          have htail_r : (fun t => y (t + fun _ => r)) = (fun t => y' (t + fun _ => r)) := by
            funext t
            calc y (t + fun _ => r)
                = y ((t + fun _ => (j + 1) * p) + fun _ => (K + 1 - (j + 1)) * p) := by
                    congr 1; funext i; dsimp; omega
              _ = y' ((t + fun _ => (j + 1) * p) + fun _ => (K + 1 - (j + 1)) * p) :=
                    congr_fun htail (t + fun _ => (j + 1) * p)
              _ = y' (t + fun _ => r) := by
                    congr 1; funext i; dsimp; omega
          have hc_eq : c y = c y' := by dsimp [c]; rw [htail_r]
          have hprev_iff := hfinv y y' hyX hy'X htail_prev
          have hball_iff : y ∈ ballOf (Yle j) ↔ y' ∈ ballOf (Yle j) :=
            hB_finv y y' hyX hy'X (by simpa [hsub_eq] using htail)
          change (y ∈ Yle j ∨ y ∈ Ycur) ↔ (y' ∈ Yle j ∨ y' ∈ Ycur)
          dsimp only [Ycur]
          simp only [Set.mem_sdiff, Set.mem_ofPred, hyX, hy'X, true_and, hc_eq, hprev_iff, hball_iff]
        · intro y hy
          rcases hy with hy0 | hy1
          · exact Nat.lt_succ_of_lt (hcolLt y hy0)
          · rw [hy1.1.2]; exact Nat.lt_succ_self j
        · intro y y' hy hy' ⟨a, b, hab, heq⟩
          rcases hy with hy0 | hy1
          · rcases hy' with hy'0 | hy'1
            · exact hsparse y y' hy0 hy'0 ⟨a, b, hab, heq⟩
            · exfalso
              exact hy'1.2 ⟨hy'1.1.1, y, hy0, b, a, fun i => ⟨(hab i).2, (hab i).1⟩,
                funext (fun t => (heq t).symm)⟩
          · rcases hy' with hy'0 | hy'1
            · exfalso
              exact hy1.2 ⟨hy1.1.1, y', hy'0, a, b, hab, funext heq⟩
            · by_cases hne : a = b
              · subst hne
                funext t
                calc y (t + fun _ => p)
                    = y ((t + ((fun _ => p) - a)) + a) := by
                        congr 1; funext i; have := (hab i).1; dsimp; omega
                  _ = y' ((t + ((fun _ => p) - a)) + a) := heq (t + ((fun _ => p) - a))
                  _ = y' (t + fun _ => p) := by
                        congr 1; funext i; have := (hab i).1; dsimp; omega
              · exfalso
                have hcol_ne := hc_col y y' hy1.1.1 hy'1.1.1 ⟨a, b, hab, hne, heq⟩
                apply hcol_ne
                ext
                rw [hy1.1.2, hy'1.1.2]
    rcases hYle_props K le_rfl with ⟨hY_sub, hY_meas, _, _, hY_sparse⟩
    refine ⟨2 * K * p, Yle K, ?_, hY_sub, hY_meas, hY_sparse, ?_⟩
    · have : 1 ≤ 2 * K := by omega
      exact le_trans hp (Nat.le_mul_of_pos_left p this)
    · intro x hxX
      by_contra hnone
      push Not at hnone
      have hdesc : ∀ m : ℕ, m ≤ K →
          ∃ a : Fin d → ℕ,
            (∀ i : Fin d, K * p - m * p ≤ a i ∧ a i ≤ K * p + m * p) ∧
            (c (fun k => x (k + a))).val < K - m := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨fun _ => K * p, fun _ => ⟨by simp, by simp⟩, ?_⟩
          rw [Nat.sub_zero]
          exact (c (fun k => x (k + fun _ => K * p))).isLt
        | succ m ih =>
          intro hmK
          rcases ih (Nat.le_of_lt hmK) with ⟨a, ha_bounds, ha_col⟩
          let x' : Configuration d := fun k => x (k + a)
          have hx'X : x' ∈ X := hX_inv x x' hxX ⟨a, 0, fun k => by simp [x']⟩
          have ha_lt : ∀ i : Fin d, a i < 2 * K * p := by
            intro i
            have := (ha_bounds i).2
            have : K * p + m * p < 2 * K * p := by
              have h1 : K + m < 2 * K := by omega
              calc K * p + m * p = (K + m) * p := (Nat.add_mul K m p).symm
                _ < (2 * K) * p := Nat.mul_lt_mul_of_pos_right h1 hp
                _ = 2 * K * p := rfl
            omega
          have hx'NotY : x' ∉ Yle K := hnone a ha_lt
          let j : ℕ := (c x').val
          have hjK : j < K := (c x').isLt
          have hYle_mono : ∀ u t : ℕ, Yle u ⊆ Yle (u + t) := by
            intro u t
            induction t with
            | zero => exact Set.Subset.rfl
            | succ t iht =>
              exact Set.Subset.trans iht Set.subset_union_left
          have hx'NotYj1 : x' ∉ Yle (j + 1) := by
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjK
            exact fun hmem => hx'NotY (ht ▸ hYle_mono (j + 1) t hmem)
          have hx'InBall : x' ∈ ballOf (Yle j) := by
            rcases Classical.em (x' ∈ ballOf (Yle j)) with hin | hnb
            · exact hin
            · exact False.elim (hx'NotYj1 (Or.inr ⟨⟨hx'X, rfl⟩, hnb⟩))
          rcases hx'InBall with ⟨_, y, hyYj, u, v, huv, heq⟩
          have ha_ge_p : ∀ i : Fin d, p ≤ a i := by
            intro i
            have h1 : 1 * p ≤ (K - m) * p := Nat.mul_le_mul_right p (by omega)
            have h2 : (K - m) * p = K * p - m * p := Nat.sub_mul K m p
            have := (ha_bounds i).1
            omega
          let a' : Fin d → ℕ := fun i => a i + u i - v i
          refine ⟨a', fun i => ?_, ?_⟩
          · have hv_lt : v i < p := (huv i).2
            have hu_lt : u i < p := (huv i).1
            have ha_lo := (ha_bounds i).1
            have ha_hi := (ha_bounds i).2
            have hmp : (m + 1) * p = m * p + p := Nat.succ_mul m p
            dsimp [a']
            omega
          · have hv_shift : ∀ k : Fin d → ℕ, x (k + (a' + v)) = y (k + v) := by
              intro k
              have hav : a' + v = a + u := by
                funext i
                have hv_le : v i ≤ a i := le_trans (Nat.le_of_lt (huv i).2) (ha_ge_p i)
                dsimp [a']; omega
              calc x (k + (a' + v))
                  = x (k + (a + u)) := by rw [hav]
                _ = x ((k + u) + a) := by congr 1; funext i; dsimp; omega
                _ = y (k + v) := congr_fun heq k
            have hr_shift : (fun k => (fun t => x (t + a')) (k + fun _ => r)) =
                (fun k => y (k + fun _ => r)) := by
              funext k
              have hv_r : ∀ i : Fin d, v i ≤ r := fun i =>
                le_trans (Nat.le_of_lt (huv i).2) (Nat.le_mul_of_pos_left p (by omega))
              calc x ((k + fun _ => r) + a')
                  = x ((k + ((fun _ => r) - v)) + (a' + v)) := by
                      congr 1; funext i; have := hv_r i; dsimp; omega
                _ = y ((k + ((fun _ => r) - v)) + v) := hv_shift (k + ((fun _ => r) - v))
                _ = y (k + fun _ => r) := by
                      congr 1; funext i; have := hv_r i; dsimp; omega
            have hc_eq : c (fun k => x (k + a')) = c y := by
              dsimp [c]; rw [hr_shift]
            have hcy_lt : (c y).val < j :=
              (hYle_props j (Nat.le_of_lt hjK)).2.2.2.1 y hyYj
            have hj_lt : j < K - m := ha_col
            rw [hc_eq]
            omega
      rcases hdesc K le_rfl with ⟨_, _, hlt0⟩
      simp at hlt0

/-- Schneider Lemma 5.4 (`lem:SparseBoundedlyDense`): any measurable `(p, q)`-regular marker set in
`X ⊆ Free d` can be refined to a measurable `(p, 3 * p)`-regular marker set in `X`. -/
lemma marker_refine_to_3p {d p q : ℕ} (hp : 1 ≤ p) (_hq : 1 ≤ q)
    {X Y : Set (Configuration d)}
    (hX_meas : MeasurableSet X)
    (hX_inv : ∀ x y : Configuration d, x ∈ X → ShiftEquivalent x y → y ∈ X)
    (hX_free : ∀ x : Configuration d, x ∈ X →
      ∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, x (k + u) = x (k + v)) → u = v)
    (_hY_sub : Y ⊆ X)
    (hY_meas : MeasurableSet Y)
    (hY_sparse : ∀ y y' : Configuration d, y ∈ Y → y' ∈ Y →
      (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < p ∧ b i < p) ∧
        ∀ k : Fin d → ℕ, y (k + a) = y' (k + b)) →
      (fun k => y (k + fun _ => p)) = (fun k => y' (k + fun _ => p)))
    (hY_dense : ∀ x : Configuration d, x ∈ X →
      ∃ a : Fin d → ℕ, (∀ i : Fin d, a i < q) ∧ (fun k => x (k + a)) ∈ Y) :
    ∃ Z : Set (Configuration d), Z ⊆ X ∧ MeasurableSet Z ∧
      (∀ z z' : Configuration d, z ∈ Z → z' ∈ Z →
        (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < p ∧ b i < p) ∧
          ∀ k : Fin d → ℕ, z (k + a) = z' (k + b)) →
        (fun k => z (k + fun _ => p)) = (fun k => z' (k + fun _ => p))) ∧
      (∀ x : Configuration d, x ∈ X →
        ∃ u : Fin d → ℕ, (∀ i : Fin d, u i < 3 * p) ∧ (fun k => x (k + u)) ∈ Z) := by
  let Grid := Fin d → Fin (2 + q)
  let Ngrid : ℕ := Fintype.card Grid
  let enumGrid : Fin Ngrid ≃ Grid := (Fintype.equivFin Grid).symm
  let cVec : Fin Ngrid → (Fin d → ℕ) := fun n i => p * (enumGrid n i).val
  have hcVec_bound : ∀ (n : Fin Ngrid) (i : Fin d), cVec n i < (2 + q) * p := by
    intro n i
    dsimp [cVec]
    have hlt : (enumGrid n i).val < 2 + q := (enumGrid n i).isLt
    calc p * (enumGrid n i).val = (enumGrid n i).val * p := Nat.mul_comm _ _
      _ < (2 + q) * p := Nat.mul_lt_mul_of_pos_right hlt hp
  let r : ℕ := (2 + q) * p + (Ngrid + 2) * p
  let Y' : Set (Configuration d) := {x : Configuration d | x ∈ X ∧ (fun k => x (k + fun _ => r)) ∈ Y}
  have hY'_meas : MeasurableSet Y' := hX_meas.inter (measurable_shift (fun _ => r) hY_meas)
  have hY'_finv : ∀ x x' : Configuration d, x ∈ X → x' ∈ X →
      (fun k => x (k + fun _ => r)) = (fun k => x' (k + fun _ => r)) → (x ∈ Y' ↔ x' ∈ Y') := by
    intro x x' hx hx' htail
    simp only [Y', Set.mem_ofPred, hx, hx', true_and]
    rw [htail]
  have hY'_sparse : ∀ y y' : Configuration d, y ∈ Y' → y' ∈ Y' →
      (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < p ∧ b i < p) ∧
        ∀ k : Fin d → ℕ, y (k + a) = y' (k + b)) →
      (fun k => y (k + fun _ => p)) = (fun k => y' (k + fun _ => p)) := by
    intro y y' hy hy' ⟨a, b, hab, heq⟩
    have hshift_eq : ∀ k : Fin d → ℕ,
        (fun t => y (t + fun _ => r)) (k + a) = (fun t => y' (t + fun _ => r)) (k + b) := by
      intro k
      calc y ((k + a) + fun _ => r)
          = y ((k + fun _ => r) + a) := by congr 1; funext i; dsimp; omega
        _ = y' ((k + fun _ => r) + b) := heq (k + fun _ => r)
        _ = y' ((k + b) + fun _ => r) := by congr 1; funext i; dsimp; omega
    have hrp_eq := hY_sparse _ _ hy.2 hy'.2 ⟨a, b, hab, hshift_eq⟩
    have hab_same : a = b := by
      have hdisp := free_displacement_unique (hX_free y hy.1) heq
        (c := fun _ => p + r) (e := fun _ => p + r) (fun k => by
          calc y (k + fun _ => p + r)
              = y ((k + fun _ => p) + fun _ => r) := by congr 1; funext i; dsimp; omega
            _ = y' ((k + fun _ => p) + fun _ => r) := congr_fun hrp_eq k
            _ = y' (k + fun _ => p + r) := by congr 1; funext i; dsimp; omega)
      funext i
      have hi := congr_fun hdisp i
      dsimp at hi; omega
    subst hab_same
    funext k
    calc y (k + fun _ => p)
        = y ((k + ((fun _ => p) - a)) + a) := by
            congr 1; funext i; have := (hab i).1; dsimp; omega
      _ = y' ((k + ((fun _ => p) - a)) + a) := heq (k + ((fun _ => p) - a))
      _ = y' (k + fun _ => p) := by
            congr 1; funext i; have := (hab i).1; dsimp; omega
  have hY'_dense : ∀ x : Configuration d, x ∈ X →
      ∃ a : Fin d → ℕ, (∀ i : Fin d, a i < q) ∧ (fun k => x (k + a)) ∈ Y' := by
    intro x hxX
    have hrxX : (fun k => x (k + fun _ => r)) ∈ X :=
      hX_inv x _ hxX ⟨fun _ => r, 0, fun k => by simp⟩
    rcases hY_dense _ hrxX with ⟨a, haq, haY⟩
    refine ⟨a, haq, hX_inv x _ hxX ⟨a, 0, fun k => by simp⟩, ?_⟩
    dsimp
    have hcomm : (fun k : Fin d → ℕ => x ((k + a) + fun _ => r)) =
        (fun k : Fin d → ℕ => x ((k + fun _ => r) + a)) := by
      funext k; congr 1; funext i; dsimp; omega
    rw [← hcomm]
    exact haY
  let fwd : Fin Ngrid → Set (Configuration d) := fun n =>
    {x : Configuration d | x ∈ X ∧
      (fun i => if ∀ j : Fin d, cVec n j ≤ i j then x (i - cVec n) else false) ∈ Y'}
  have hfwd_iff : ∀ (n : Fin Ngrid) (x : Configuration d),
      x ∈ fwd n ↔ x ∈ X ∧ ∃ y ∈ Y', x = (fun k => y (k + cVec n)) := by
    intro n x
    simp only [fwd, Set.mem_ofPred]
    constructor
    · rintro ⟨hxX, hpadY'⟩
      refine ⟨hxX, _, hpadY', ?_⟩
      funext k
      have hc : ∀ j : Fin d, cVec n j ≤ k j + cVec n j := fun j => Nat.le_add_left _ _
      dsimp
      rw [if_pos hc]
      congr 1; funext j; dsimp; omega
    · rintro ⟨hxX, y, hyY', rfl⟩
      refine ⟨hxX, ?_⟩
      let padX : Configuration d :=
        fun i => if ∀ j : Fin d, cVec n j ≤ i j then y ((i - cVec n) + cVec n) else false
      have hpadX_mem : padX ∈ X := by
        apply hX_inv (fun k => y (k + cVec n)) padX hxX
        refine ⟨0, cVec n, fun k => ?_⟩
        have hc : ∀ j : Fin d, cVec n j ≤ k j + cVec n j := fun j => Nat.le_add_left _ _
        dsimp [padX]
        rw [if_pos hc]
        congr 1; funext j; dsimp; omega
      have hr_eq : (fun k => padX (k + fun _ => r)) = (fun k => y (k + fun _ => r)) := by
        funext k
        have hc_le : ∀ j : Fin d, cVec n j ≤ k j + r := by
          intro j
          have := hcVec_bound n j
          dsimp [r]; omega
        dsimp [padX]
        rw [if_pos hc_le]
        congr 1
        funext j
        have := hcVec_bound n j
        dsimp [r]; omega
      exact (hY'_finv padX y hpadX_mem hyY'.1 hr_eq).mpr hyY'
  have hfwd_meas : ∀ n : Fin Ngrid, MeasurableSet (fwd n) := by
    intro n
    have hpad := measurable_padShift 0 (cVec n) hY'_meas
    have hset : fwd n = X ∩ (fun x : Configuration d => fun i : Fin d → ℕ =>
        if ∀ j : Fin d, cVec n j ≤ i j then x (i - cVec n + 0) else false) ⁻¹' Y' := by
      ext x; simp [fwd]
    rw [hset]
    exact hX_meas.inter hpad
  have hfwd_finv : ∀ (n : Fin Ngrid) (x x' : Configuration d), x ∈ X → x' ∈ X →
      (fun k => x (k + fun _ => (Ngrid + 2) * p)) =
      (fun k => x' (k + fun _ => (Ngrid + 2) * p)) → (x ∈ fwd n ↔ x' ∈ fwd n) := by
    intro n x x' hxX hx'X htail
    simp only [fwd, Set.mem_ofPred, hxX, hx'X, true_and]
    let px : Configuration d := fun i => if ∀ j : Fin d, cVec n j ≤ i j then x (i - cVec n) else false
    let px' : Configuration d := fun i => if ∀ j : Fin d, cVec n j ≤ i j then x' (i - cVec n) else false
    have hpxX : px ∈ X := hX_inv x px hxX ⟨0, cVec n, fun k => by
      have hc : ∀ j : Fin d, cVec n j ≤ k j + cVec n j := fun j => Nat.le_add_left _ _
      dsimp [px]; rw [if_pos hc]; congr 1; funext j; dsimp; omega⟩
    have hpx'X : px' ∈ X := hX_inv x' px' hx'X ⟨0, cVec n, fun k => by
      have hc : ∀ j : Fin d, cVec n j ≤ k j + cVec n j := fun j => Nat.le_add_left _ _
      dsimp [px']; rw [if_pos hc]; congr 1; funext j; dsimp; omega⟩
    apply hY'_finv px px' hpxX hpx'X
    funext k
    have hc_le : ∀ j : Fin d, cVec n j ≤ k j + r := by
      intro j; have := hcVec_bound n j; dsimp [r]; omega
    dsimp [px, px']
    rw [if_pos hc_le, if_pos hc_le]
    have hidx : (k + fun _ : Fin d => r) - cVec n =
        (k + ((fun _ => (2 + q) * p) - cVec n)) + (fun _ => (Ngrid + 2) * p) := by
      funext j
      have := hcVec_bound n j
      dsimp [r]; omega
    rw [hidx]
    exact congr_fun htail (k + ((fun _ => (2 + q) * p) - cVec n))
  have hfwd_sparse : ∀ (n : Fin Ngrid) (z₀ z₁ : Configuration d), z₀ ∈ fwd n → z₁ ∈ fwd n →
      (∃ u v : Fin d → ℕ, (∀ i : Fin d, u i < p ∧ v i < p) ∧
        ∀ k : Fin d → ℕ, z₀ (k + u) = z₁ (k + v)) →
      (fun k => z₀ (k + fun _ => p)) = (fun k => z₁ (k + fun _ => p)) := by
    intro n z₀ z₁ hz₀ hz₁ ⟨u, v, huv, heq⟩
    rcases (hfwd_iff n z₀).mp hz₀ with ⟨_, y₀, hy₀Y', rfl⟩
    rcases (hfwd_iff n z₁).mp hz₁ with ⟨_, y₁, hy₁Y', rfl⟩
    let y₁' : Configuration d :=
      fun i => if ∀ j : Fin d, v j ≤ i j then y₀ (i - v + u) else false
    have hy₁'X : y₁' ∈ X := hX_inv y₀ y₁' hy₀Y'.1 ⟨u, v,
      fun k => (congr_fun (padShift_shift_eq u v y₀) k).symm⟩
    have hp_c_eq : ∀ k : Fin d → ℕ,
        y₁' (k + cVec n + fun _ => p) = y₁ (k + cVec n + fun _ => p) := by
      intro k
      have hv_le : ∀ j : Fin d, v j ≤ k j + cVec n j + p := fun j =>
        le_trans (Nat.le_of_lt (huv j).2) (Nat.le_add_left p (k j + cVec n j))
      dsimp [y₁']
      rw [if_pos hv_le]
      have hidx : ((k + cVec n + (fun _ : Fin d => p)) - v) + u =
          ((k + ((fun _ => p) - v)) + u) + cVec n := by
        funext j; have := (huv j).2; dsimp; omega
      have hidx2 : k + cVec n + (fun _ : Fin d => p) =
          ((k + ((fun _ => p) - v)) + v) + cVec n := by
        funext j; have := (huv j).2; dsimp; omega
      rw [hidx, hidx2]
      exact heq (k + ((fun _ => p) - v))
    have hr_eq : (fun k => y₁' (k + fun _ => r)) = (fun k => y₁ (k + fun _ => r)) := by
      funext k
      have hp_le_N : p ≤ (Ngrid + 2) * p := Nat.le_mul_of_pos_left p (by omega)
      have hc_le : ∀ j : Fin d, cVec n j + p ≤ r := by
        intro j; have := hcVec_bound n j; dsimp [r]; omega
      calc y₁' (k + fun _ => r)
          = y₁' ((k + ((fun _ => r) - (cVec n + fun _ => p))) + cVec n + fun _ => p) := by
              congr 1; funext j; have := hc_le j; dsimp; omega
        _ = y₁ ((k + ((fun _ => r) - (cVec n + fun _ => p))) + cVec n + fun _ => p) :=
              hp_c_eq (k + ((fun _ => r) - (cVec n + fun _ => p)))
        _ = y₁ (k + fun _ => r) := by
              congr 1; funext j; have := hc_le j; dsimp; omega
    have hy₁'Y' : y₁' ∈ Y' := (hY'_finv y₁' y₁ hy₁'X hy₁Y'.1 hr_eq).mpr hy₁Y'
    have hy₀_y₁'_eq := hY'_sparse y₀ y₁' hy₀Y' hy₁'Y' ⟨u, v, huv, fun k =>
      (congr_fun (padShift_shift_eq u v y₀) k).symm⟩
    funext k
    calc y₀ ((k + fun _ => p) + cVec n)
        = y₀ ((k + cVec n) + fun _ => p) := by congr 1; funext j; dsimp; omega
      _ = y₁' ((k + cVec n) + fun _ => p) := congr_fun hy₀_y₁'_eq (k + cVec n)
      _ = y₁ ((k + cVec n) + fun _ => p) := hp_c_eq k
      _ = y₁ ((k + fun _ => p) + cVec n) := by congr 1; funext j; dsimp; omega
  let ballOf : Set (Configuration d) → Set (Configuration d) := fun W =>
    {x : Configuration d | x ∈ X ∧ ∃ y ∈ W, ∃ a b : Fin d → ℕ,
      (∀ i : Fin d, a i < p ∧ b i < p) ∧
      (fun k => x (k + a)) = (fun k => y (k + b))}
  let Zle : ℕ → Set (Configuration d) := fun m =>
    Nat.rec ∅ (fun j prev =>
      if hj : j < Ngrid then prev ∪ (fwd ⟨j, hj⟩ \ ballOf prev) else prev) m
  have hZle_props : ∀ m : ℕ, m ≤ Ngrid →
      Zle m ⊆ X ∧
      MeasurableSet (Zle m) ∧
      (∀ z z' : Configuration d, z ∈ X → z' ∈ X →
        (fun k => z (k + fun _ => (Ngrid + 2 - m) * p)) =
        (fun k => z' (k + fun _ => (Ngrid + 2 - m) * p)) → (z ∈ Zle m ↔ z' ∈ Zle m)) ∧
      (∀ z z' : Configuration d, z ∈ Zle m → z' ∈ Zle m →
        (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < p ∧ b i < p) ∧
          ∀ k : Fin d → ℕ, z (k + a) = z' (k + b)) →
        (fun k => z (k + fun _ => p)) = (fun k => z' (k + fun _ => p))) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Set.empty_subset X, MeasurableSet.empty, fun _ _ _ _ _ => Iff.rfl,
        fun _ _ hz => False.elim hz⟩
    | succ j ih =>
      intro hjN
      have hjl : j < Ngrid := hjN
      rcases ih (Nat.le_of_lt hjl) with ⟨hsub, hmeas, hfinv, hsparse⟩
      have hps : p ≤ (Ngrid + 2 - j) * p := by
        have : 1 ≤ Ngrid + 2 - j := by omega
        simpa using Nat.mul_le_mul_right p this
      rcases openBall_measurable_and_finv hp hps hX_meas hX_inv hsub hmeas hfinv with
        ⟨hB_meas, hB_finv⟩
      have hstep_eq : Zle (j + 1) = Zle j ∪ (fwd ⟨j, hjl⟩ \ ballOf (Zle j)) := by
        change (if hj : j < Ngrid then Zle j ∪ (fwd ⟨j, hj⟩ \ ballOf (Zle j)) else Zle j) = _
        rw [dif_pos hjl]
      rw [hstep_eq]
      refine ⟨?_, hmeas.union ((hfwd_meas ⟨j, hjl⟩).diff hB_meas), ?_, ?_⟩
      · intro z hz
        rcases hz with hz0 | hz1
        · exact hsub hz0
        · exact hz1.1.1
      · intro z z' hzX hz'X htail
        have hadd1 : (Ngrid + 2 - j) * p = p + (Ngrid + 2 - (j + 1)) * p := by
          have : Ngrid + 2 - j = 1 + (Ngrid + 2 - (j + 1)) := by omega
          rw [this, Nat.add_mul, one_mul]
        have htail_prev : (fun k => z (k + fun _ => (Ngrid + 2 - j) * p)) =
            (fun k => z' (k + fun _ => (Ngrid + 2 - j) * p)) := by
          funext k
          calc z (k + fun _ => (Ngrid + 2 - j) * p)
              = z ((k + fun _ => p) + fun _ => (Ngrid + 2 - (j + 1)) * p) := by
                  congr 1; funext i; dsimp; omega
            _ = z' ((k + fun _ => p) + fun _ => (Ngrid + 2 - (j + 1)) * p) :=
                  congr_fun htail (k + fun _ => p)
            _ = z' (k + fun _ => (Ngrid + 2 - j) * p) := by
                  congr 1; funext i; dsimp; omega
        have hadd2 : (Ngrid + 2) * p = (j + 1) * p + (Ngrid + 2 - (j + 1)) * p := by
          rw [← Nat.add_mul]; congr 1; omega
        have htail_top : (fun k => z (k + fun _ => (Ngrid + 2) * p)) =
            (fun k => z' (k + fun _ => (Ngrid + 2) * p)) := by
          funext k
          calc z (k + fun _ => (Ngrid + 2) * p)
              = z ((k + fun _ => (j + 1) * p) + fun _ => (Ngrid + 2 - (j + 1)) * p) := by
                  congr 1; funext i; dsimp; omega
            _ = z' ((k + fun _ => (j + 1) * p) + fun _ => (Ngrid + 2 - (j + 1)) * p) :=
                  congr_fun htail (k + fun _ => (j + 1) * p)
            _ = z' (k + fun _ => (Ngrid + 2) * p) := by
                  congr 1; funext i; dsimp; omega
        have hsub_eq : (Ngrid + 2 - j) * p - p = (Ngrid + 2 - (j + 1)) * p := by
          have : Ngrid + 2 - j = (Ngrid + 2 - (j + 1)) + 1 := by omega
          rw [this, Nat.add_mul, one_mul, Nat.add_sub_cancel]
        have h1 := hfinv z z' hzX hz'X htail_prev
        have h2 := hfwd_finv ⟨j, hjl⟩ z z' hzX hz'X htail_top
        have h3 : z ∈ ballOf (Zle j) ↔ z' ∈ ballOf (Zle j) :=
          hB_finv z z' hzX hz'X (by simpa [hsub_eq] using htail)
        simp only [Set.mem_union, Set.mem_sdiff, h1, h2, h3]
      · intro z z' hz hz' ⟨a, b, hab, heq⟩
        rcases hz with hz0 | hz1
        · rcases hz' with hz'0 | hz'1
          · exact hsparse z z' hz0 hz'0 ⟨a, b, hab, heq⟩
          · exfalso
            exact hz'1.2 ⟨hz'1.1.1, z, hz0, b, a, fun i => ⟨(hab i).2, (hab i).1⟩,
              funext (fun k => (heq k).symm)⟩
        · rcases hz' with hz'0 | hz'1
          · exfalso
            exact hz1.2 ⟨hz1.1.1, z', hz'0, a, b, hab, funext heq⟩
          · exact hfwd_sparse ⟨j, hjl⟩ z z' hz1.1 hz'1.1 ⟨a, b, hab, heq⟩
  rcases hZle_props Ngrid le_rfl with ⟨hZ_sub, hZ_meas, _, hZ_sparse⟩
  have hZle_mono : ∀ u v : ℕ, u ≤ v → Zle u ⊆ Zle v := by
    have hstep_mono : ∀ u t : ℕ, Zle u ⊆ Zle (u + t) := by
      intro u t
      induction t with
      | zero => exact Set.Subset.rfl
      | succ t iht =>
        refine Set.Subset.trans iht ?_
        change Zle (u + t) ⊆ (if hj : u + t < Ngrid then Zle (u + t) ∪ (fwd ⟨u + t, hj⟩ \ ballOf (Zle (u + t))) else Zle (u + t))
        by_cases hlt : u + t < Ngrid
        · rw [dif_pos hlt]; exact Set.subset_union_left
        · rw [dif_neg hlt]
    intro u v huv
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le huv
    exact hstep_mono u t
  refine ⟨Zle Ngrid, hZ_sub, hZ_meas, hZ_sparse, ?_⟩
  intro x hxX
  let x₀ : Configuration d :=
    fun i => if ∀ j : Fin d, q ≤ i j then x (i - fun _ => q) else false
  have hx₀_shift : (fun k => x₀ (k + fun _ => q)) = x := by
    funext k
    have hq_le : ∀ j : Fin d, q ≤ k j + q := fun j => Nat.le_add_left q (k j)
    dsimp [x₀]
    rw [if_pos hq_le]
    congr 1; funext j; dsimp; omega
  have hx₀X : x₀ ∈ X := hX_inv x x₀ hxX ⟨0, fun _ => q, fun k => (congr_fun hx₀_shift k).symm⟩
  rcases hY'_dense x₀ hx₀X with ⟨a, haq, haY'⟩
  let y : Configuration d := fun k => x₀ (k + a)
  let b : Fin d → ℕ := fun i => q - a i
  have hby_eq : (fun k => y (k + b)) = x := by
    funext k
    have hk := congr_fun hx₀_shift k
    dsimp [y] at hk ⊢
    calc x₀ ((k + b) + a)
        = x₀ (k + fun _ => q) := by
            congr 1; funext i; have := haq i; dsimp [b]; omega
      _ = x k := hk
  let dRem : Fin d → ℕ := fun i => (p - b i % p) % p
  have hdRem_lt : ∀ i : Fin d, dRem i < p := fun i => Nat.mod_lt _ hp
  let mGrid : Grid := fun i =>
    ⟨(b i + p + dRem i) / p, by
      have hbi : b i ≤ q := Nat.sub_le q (a i)
      have hdi : dRem i < p := hdRem_lt i
      have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q hp
      have hexp : (2 + q) * p = 2 * p + q * p := Nat.add_mul 2 q p
      have hnum : b i + p + dRem i < (2 + q) * p := by omega
      exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hnum)⟩
  let nIdx : Fin Ngrid := enumGrid.symm mGrid
  have hcVec_eq : cVec nIdx = b + (fun _ => p) + dRem := by
    funext i
    dsimp [cVec, nIdx]
    rw [Equiv.apply_symm_apply]
    dsimp [mGrid, dRem]
    have hrem : (b i + p + (p - b i % p) % p) % p = 0 := by
      have hlt : b i % p < p := Nat.mod_lt _ hp
      by_cases h0 : b i % p = 0
      · simp [h0]
      · have hlt2 : p - b i % p < p := Nat.sub_lt hp (Nat.pos_of_ne_zero h0)
        have hmul : b i + p + (p - b i % p) = (b i / p + 2) * p := by
          have hdiv := Nat.div_add_mod (b i) p
          have hcomm : p * (b i / p) = (b i / p) * p := Nat.mul_comm _ _
          have hdist : (b i / p + 2) * p = (b i / p) * p + 2 * p := Nat.add_mul _ 2 p
          omega
        rw [Nat.mod_eq_of_lt hlt2, hmul, Nat.mul_mod_left]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrem)
  let cy : Configuration d := fun k => y (k + cVec nIdx)
  have hcy_eq_x : cy = (fun k => x (k + ((fun _ => p) + dRem))) := by
    funext k
    dsimp [cy]
    rw [hcVec_eq, ← hby_eq]
    dsimp
    congr 1; funext i; dsimp; omega
  have hcy_fwd : cy ∈ fwd nIdx := by
    rw [hfwd_iff nIdx cy]
    exact ⟨hX_inv y cy haY'.1 ⟨cVec nIdx, 0, fun k => by simp [cy]⟩, y, haY', rfl⟩
  rcases Classical.em (cy ∈ ballOf (Zle nIdx.val)) with hcy_ball | hcy_ball
  · rcases hcy_ball with ⟨_, z, hzZ, s, t, hst, hst_eq⟩
    let u : Fin d → ℕ := fun i => dRem i + p - t i + s i
    refine ⟨u, fun i => ?_, ?_⟩
    · have := hdRem_lt i
      have := (hst i).1
      have := (hst i).2
      dsimp [u]; omega
    · have hp_le_S : p ≤ (Ngrid + 2 - nIdx.val) * p := by
        have : 1 ≤ Ngrid + 2 - nIdx.val := by omega
        simpa using Nat.mul_le_mul_right p this
      have huxX : (fun k => x (k + u)) ∈ X :=
        hX_inv x _ hxX ⟨u, 0, fun k => by simp⟩
      have hzX : z ∈ X := (hZle_props nIdx.val (Nat.le_of_lt nIdx.isLt)).1 hzZ
      have hp_eq : (fun k => (fun q0 => x (q0 + u)) (k + fun _ => p)) =
          (fun k => z (k + fun _ => p)) := by
        funext k
        have h1 := congr_fun hst_eq (k + ((fun _ => p) - t))
        have hcy_k : cy ((k + ((fun _ => p) - t)) + s) = x ((k + fun _ => p) + u) := by
          rw [hcy_eq_x]
          dsimp
          congr 1
          funext i
          have := (hst i).2
          dsimp [u]; omega
        have hz_k : z ((k + ((fun _ => p) - t)) + t) = z (k + fun _ => p) := by
          congr 1
          funext i
          have := (hst i).2
          dsimp; omega
        exact hcy_k.symm.trans (h1.trans hz_k)
      have hS_eq : (fun k => (fun q0 => x (q0 + u)) (k + fun _ => (Ngrid + 2 - nIdx.val) * p)) =
          (fun k => z (k + fun _ => (Ngrid + 2 - nIdx.val) * p)) := by
        funext k
        calc x ((k + fun _ => (Ngrid + 2 - nIdx.val) * p) + u)
            = x (((k + ((fun _ => (Ngrid + 2 - nIdx.val) * p) - fun _ => p)) + fun _ => p) + u) := by
                congr 1; funext i; dsimp; omega
          _ = z ((k + ((fun _ => (Ngrid + 2 - nIdx.val) * p) - fun _ => p)) + fun _ => p) :=
                congr_fun hp_eq (k + ((fun _ => (Ngrid + 2 - nIdx.val) * p) - fun _ => p))
          _ = z (k + fun _ => (Ngrid + 2 - nIdx.val) * p) := by
                congr 1; funext i; dsimp; omega
      have hmem_n : (fun k => x (k + u)) ∈ Zle nIdx.val :=
        ((hZle_props nIdx.val (Nat.le_of_lt nIdx.isLt)).2.2.1 _ z huxX hzX hS_eq).mpr hzZ
      exact hZle_mono nIdx.val Ngrid (Nat.le_of_lt nIdx.isLt) hmem_n
  · refine ⟨(fun _ => p) + dRem, fun i => ?_, ?_⟩
    · have := hdRem_lt i; dsimp; omega
    · rw [← hcy_eq_x]
      have hmem_succ : cy ∈ Zle (nIdx.val + 1) := by
        change cy ∈ (if hj : nIdx.val < Ngrid then
          Zle nIdx.val ∪ (fwd ⟨nIdx.val, hj⟩ \ ballOf (Zle nIdx.val)) else Zle nIdx.val)
        rw [dif_pos nIdx.isLt]
        exact Or.inr ⟨hcy_fwd, hcy_ball⟩
      exact hZle_mono (nIdx.val + 1) Ngrid nIdx.isLt hmem_succ

/-- Schneider Theorem 4.4 + Lemma 4.3 (`thm:RegularHS` + `lem:cascade`): if `X ⊆ Free d` admits
`(n, 3 * n)`-regular measurable marker sets for every `n ≥ 1`, then `ShiftEquivalent` on `X`
Borel-reduces to `TailEquivalent`. -/
lemma regular_3n_reduces {d : ℕ} {X : Set (Configuration d)}
    (hX_meas : MeasurableSet X)
    (hX_inv : ∀ x y : Configuration d, x ∈ X → ShiftEquivalent x y → y ∈ X)
    (Z : ℕ → Set (Configuration d))
    (hZ_meas : ∀ n : ℕ, 1 ≤ n → MeasurableSet (Z n))
    (hZ_sparse : ∀ (n : ℕ), 1 ≤ n → ∀ z z' : Configuration d, z ∈ Z n → z' ∈ Z n →
      (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < n ∧ b i < n) ∧
        ∀ k : Fin d → ℕ, z (k + a) = z' (k + b)) →
      (fun k => z (k + fun _ => n)) = (fun k => z' (k + fun _ => n)))
    (hZ_dense : ∀ (n : ℕ), 1 ≤ n → ∀ x : Configuration d, x ∈ X →
      ∃ a : Fin d → ℕ, (∀ i : Fin d, a i < 3 * n) ∧ (fun k => x (k + a)) ∈ Z n) :
    ∃ F : Configuration d → (ℕ → ℕ → Bool), Measurable F ∧
      ∀ x y : Configuration d, x ∈ X → y ∈ X →
        (ShiftEquivalent x y ↔ TailEquivalent (F x) (F y)) := by
  have hgStep_exists : ∀ n : ℕ, 1 ≤ n →
      ∃ g : Configuration d → Configuration d,
        Measurable g ∧
        (∀ x : Configuration d, x ∈ X → g x ∈ X) ∧
        (∀ x : Configuration d, x ∈ X →
          ∃ a b : Fin d → ℕ, (∀ i : Fin d, a i ≤ 8 * n ∧ b i ≤ 8 * n) ∧
            ∀ k : Fin d → ℕ, x (k + a) = g x (k + b)) ∧
        (∀ x₀ : Configuration d, x₀ ∈ X →
          ∃ qFn : Configuration d → (Fin d → Fin 7),
            ∀ y₁ y₂ : Configuration d, y₁ ∈ X → y₂ ∈ X →
              (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < n ∧ b i < n) ∧
                ∀ k : Fin d → ℕ, x₀ (k + a) = y₁ (k + b)) →
              (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < n ∧ b i < n) ∧
                ∀ k : Fin d → ℕ, x₀ (k + a) = y₂ (k + b)) →
              qFn y₁ = qFn y₂ → g y₁ = g y₂) := by
    intro n hn
    have h2n : 1 ≤ 2 * n := by omega
    let Box := Fin d → Fin (6 * n)
    let Nbox : ℕ := Fintype.card Box
    let enumBox : Fin Nbox ≃ Box := (Fintype.equivFin Box).symm
    let boxVec : ℕ → (Fin d → ℕ) := fun m i =>
      if hm : m < Nbox then (enumBox ⟨m, hm⟩ i).val else 0
    have hbox_lt : ∀ (m : ℕ) (i : Fin d), boxVec m i < 6 * n := by
      intro m i
      dsimp [boxVec]
      by_cases hm : m < Nbox
      · rw [dif_pos hm]; exact (enumBox ⟨m, hm⟩ i).isLt
      · rw [dif_neg hm]; omega
    let hitPred : ℕ → Configuration d → Prop := fun m x =>
      (fun k => x (k + boxVec m)) ∈ Z (2 * n)
    have hhit_meas : ∀ m : ℕ, MeasurableSet {x : Configuration d | hitPred m x} :=
      fun m => measurable_shift (boxVec m) (hZ_meas (2 * n) h2n)
    let selIdx : Configuration d → ℕ :=
      fun x => if h : ∃ m : ℕ, hitPred m x then Nat.find h else 0
    have hsel_meas : Measurable selIdx := measurable_natFind hitPred hhit_meas
    let tau : Configuration d → Configuration d :=
      fun x k => x (k + boxVec (selIdx x))
    let g : Configuration d → Configuration d :=
      fun x k => tau x (k + fun _ => 2 * n)
    have htau_meas : Measurable tau := by
      rw [measurable_pi_iff]
      intro k
      apply measurable_of_levelSets
      intro b
      have hset : {x : Configuration d | tau x k = b} =
          ⋃ m : ℕ, ({x : Configuration d | selIdx x = m} ∩
            {x : Configuration d | x (k + boxVec m) = b}) := by
        ext x
        simp only [tau, Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hb => ⟨selIdx x, rfl, hb⟩, fun ⟨m, hm, hb⟩ => hm ▸ hb⟩
      rw [hset]
      exact MeasurableSet.iUnion (fun m =>
        (measurableSet_eq_countable hsel_meas measurable_const).inter
          (measurableSet_eq_countable (measurable_pi_apply (k + boxVec m)) measurable_const))
    have hg_meas : Measurable g := (measurable_shift (fun _ => 2 * n)).comp htau_meas
    have htau_spec : ∀ x : Configuration d, x ∈ X → tau x ∈ Z (2 * n) := by
      intro x hxX
      rcases hZ_dense (2 * n) h2n x hxX with ⟨a, ha, haZ⟩
      have ha6 : ∀ i : Fin d, a i < 6 * n := fun i => by have := ha i; omega
      let bFin : Box := fun i => ⟨a i, ha6 i⟩
      let m0 : Fin Nbox := enumBox.symm bFin
      have hbox_m0 : boxVec m0.val = a := by
        funext i
        change (if hm : m0.val < Nbox then (enumBox ⟨m0.val, hm⟩ i).val else 0) = a i
        rw [dif_pos m0.isLt]
        change (enumBox m0 i).val = a i
        rw [Equiv.apply_symm_apply]
      have hex : ∃ m : ℕ, hitPred m x := ⟨m0.val, by dsimp [hitPred]; rwa [hbox_m0]⟩
      exact natFindDite_spec hex
    refine ⟨g, hg_meas, ?_, ?_, ?_⟩
    · intro x hxX
      exact hX_inv x (g x) hxX ⟨boxVec (selIdx x) + fun _ => 2 * n, 0,
        fun k => by dsimp [g, tau]; congr 1; funext i; dsimp; omega⟩
    · intro x _
      refine ⟨boxVec (selIdx x) + fun _ => 2 * n, 0, fun i => ⟨?_, Nat.zero_le _⟩, fun k => ?_⟩
      · have := hbox_lt (selIdx x) i; dsimp; omega
      · dsimp [g, tau]; congr 1; funext i; dsimp; omega
    · intro x₀ _
      let qFn : Configuration d → (Fin d → Fin 7) := fun y =>
        if hy : ∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < n ∧ b i < n) ∧
            ∀ k : Fin d → ℕ, x₀ (k + a) = y (k + b) then
          let a := Classical.choose hy
          fun i => ⟨(a i + boxVec (selIdx y) i) / n, by
            have ha_lt := ((Classical.choose_spec (Classical.choose_spec hy)).1 i).1
            have hc_lt := hbox_lt (selIdx y) i
            have hsum : a i + boxVec (selIdx y) i < 7 * n := by dsimp [a]; omega
            exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hsum)⟩
        else fun _ => ⟨0, by decide⟩
      refine ⟨qFn, fun y₁ y₂ hy₁X hy₂X hb₁ hb₂ hq_eq => ?_⟩
      dsimp [qFn] at hq_eq
      rw [dif_pos hb₁, dif_pos hb₂] at hq_eq
      set a₁ := Classical.choose hb₁
      set b₁ := Classical.choose (Classical.choose_spec hb₁)
      have hspec₁ := Classical.choose_spec (Classical.choose_spec hb₁)
      set a₂ := Classical.choose hb₂
      set b₂ := Classical.choose (Classical.choose_spec hb₂)
      have hspec₂ := Classical.choose_spec (Classical.choose_spec hb₂)
      let r₁ : Fin d → ℕ := fun i => (a₁ i + boxVec (selIdx y₁) i) % n
      let r₂ : Fin d → ℕ := fun i => (a₂ i + boxVec (selIdx y₂) i) % n
      let uQuot : Fin d → ℕ := fun i => (a₁ i + boxVec (selIdx y₁) i) / n
      have huQuot₂ : (fun i => (a₂ i + boxVec (selIdx y₂) i) / n) = uQuot := by
        funext i
        have hi := congr_fun hq_eq i
        exact (Fin.ext_iff.mp hi).symm
      have htau₁_eq : ∀ k : Fin d → ℕ,
          tau y₁ (k + b₁) = x₀ (k + (fun i => uQuot i * n) + r₁) := by
        intro k
        have hdiv : a₁ + boxVec (selIdx y₁) = (fun i => uQuot i * n) + r₁ := by
          funext i
          dsimp [uQuot, r₁]
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod (a₁ i + boxVec (selIdx y₁) i) n).symm
        have hk := (hspec₁.2 (k + boxVec (selIdx y₁))).symm
        dsimp [tau]
        calc y₁ (k + b₁ + boxVec (selIdx y₁))
            = y₁ ((k + boxVec (selIdx y₁)) + b₁) := by congr 1; funext j; dsimp; omega
          _ = x₀ ((k + boxVec (selIdx y₁)) + a₁) := hk
          _ = x₀ (k + (a₁ + boxVec (selIdx y₁))) := by congr 1; funext j; dsimp; omega
          _ = x₀ (k + (fun i => uQuot i * n) + r₁) := by rw [hdiv, add_assoc]
      have htau₂_eq : ∀ k : Fin d → ℕ,
          tau y₂ (k + b₂) = x₀ (k + (fun i => uQuot i * n) + r₂) := by
        intro k
        have hdiv : a₂ + boxVec (selIdx y₂) = (fun i => uQuot i * n) + r₂ := by
          rw [← huQuot₂]
          funext i
          dsimp [r₂]
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod (a₂ i + boxVec (selIdx y₂) i) n).symm
        have hk := (hspec₂.2 (k + boxVec (selIdx y₂))).symm
        dsimp [tau]
        calc y₂ (k + b₂ + boxVec (selIdx y₂))
            = y₂ ((k + boxVec (selIdx y₂)) + b₂) := by congr 1; funext j; dsimp; omega
          _ = x₀ ((k + boxVec (selIdx y₂)) + a₂) := hk
          _ = x₀ (k + (a₂ + boxVec (selIdx y₂))) := by congr 1; funext j; dsimp; omega
          _ = x₀ (k + (fun i => uQuot i * n) + r₂) := by rw [hdiv, add_assoc]
      let s₁ : Fin d → ℕ := ((fun _ => n) - r₁) + b₁
      let s₂ : Fin d → ℕ := ((fun _ => n) - r₂) + b₂
      have hs_lt : ∀ i : Fin d, s₁ i < 2 * n ∧ s₂ i < 2 * n := by
        intro i
        have hr₁ : r₁ i < n := Nat.mod_lt _ hn
        have hr₂ : r₂ i < n := Nat.mod_lt _ hn
        have hb₁_lt : b₁ i < n := (hspec₁.1 i).2
        have hb₂_lt : b₂ i < n := (hspec₂.1 i).2
        dsimp [s₁, s₂]; omega
      have hs_eq : ∀ k : Fin d → ℕ, tau y₁ (k + s₁) = tau y₂ (k + s₂) := by
        intro k
        have hr₁ : ∀ i : Fin d, r₁ i ≤ n := fun i => Nat.le_of_lt (Nat.mod_lt _ hn)
        have hr₂ : ∀ i : Fin d, r₂ i ≤ n := fun i => Nat.le_of_lt (Nat.mod_lt _ hn)
        have h1 := htau₁_eq (k + ((fun _ => n) - r₁))
        have h2 := htau₂_eq (k + ((fun _ => n) - r₂))
        have lhs_eq : tau y₁ (k + s₁) = x₀ (k + (fun i => uQuot i * n) + fun _ => n) := by
          calc tau y₁ (k + s₁)
              = tau y₁ ((k + ((fun _ => n) - r₁)) + b₁) := by
                  congr 1; funext i; dsimp [s₁]; omega
            _ = x₀ ((k + ((fun _ => n) - r₁)) + (fun i => uQuot i * n) + r₁) := h1
            _ = x₀ (k + (fun i => uQuot i * n) + fun _ => n) := by
                  congr 1; funext i; have := hr₁ i; dsimp; omega
        have rhs_eq : tau y₂ (k + s₂) = x₀ (k + (fun i => uQuot i * n) + fun _ => n) := by
          calc tau y₂ (k + s₂)
              = tau y₂ ((k + ((fun _ => n) - r₂)) + b₂) := by
                  congr 1; funext i; dsimp [s₂]; omega
            _ = x₀ ((k + ((fun _ => n) - r₂)) + (fun i => uQuot i * n) + r₂) := h2
            _ = x₀ (k + (fun i => uQuot i * n) + fun _ => n) := by
                  congr 1; funext i; have := hr₂ i; dsimp; omega
        exact lhs_eq.trans rhs_eq.symm
      exact hZ_sparse (2 * n) h2n (tau y₁) (tau y₂)
        (htau_spec y₁ hy₁X) (htau_spec y₂ hy₂X) ⟨s₁, s₂, hs_lt, hs_eq⟩
  choose gStep hg_meas hg_inX hg_disp hg_ball using fun (n : ℕ+) => hgStep_exists n.val n.pos
  let radSum : ℕ → (ℕ+ × ℕ) := fun k =>
    Nat.rec (⟨1, Nat.one_pos⟩, 8)
      (fun k prev =>
        let nextR : ℕ := 2 * prev.2 + k + 2
        have hpos : 0 < nextR := by omega
        (⟨nextR, hpos⟩, prev.2 + 8 * nextR)) k
  let f : ℕ → Configuration d → Configuration d := fun k =>
    Nat.rec (gStep (radSum 0).1) (fun k prev => gStep (radSum (k + 1)).1 ∘ prev) k
  have hf_meas : ∀ k : ℕ, Measurable (f k) := by
    intro k
    induction k with
    | zero => exact hg_meas (radSum 0).1
    | succ k ih => exact (hg_meas (radSum (k + 1)).1).comp ih
  have hf_inX : ∀ (k : ℕ) (x : Configuration d), x ∈ X → f k x ∈ X := by
    intro k
    induction k with
    | zero => intro x hx; exact hg_inX (radSum 0).1 x hx
    | succ k ih => intro x hx; exact hg_inX (radSum (k + 1)).1 (f k x) (ih x hx)
  have hf_disp : ∀ (k : ℕ) (x : Configuration d), x ∈ X →
      ∃ a b : Fin d → ℕ, (∀ i : Fin d, a i ≤ (radSum k).2 ∧ b i ≤ (radSum k).2) ∧
        ∀ t : Fin d → ℕ, x (t + a) = f k x (t + b) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simpa [f, radSum] using hg_disp (radSum 0).1 x hx
    | succ k ih =>
      intro x hx
      have h1 := ih x hx
      have h2 := hg_disp (radSum (k + 1)).1 (f k x) (hf_inX k x hx)
      simpa [f, radSum] using shiftLe_trans h1 h2
  have hf_shift : ∀ (k : ℕ) (x : Configuration d), x ∈ X → ShiftEquivalent x (f k x) := by
    intro k x hx
    rcases hf_disp k x hx with ⟨a, b, _, heq⟩
    exact ⟨a, b, heq⟩
  have hf_mono : ∀ (k : ℕ) (x y : Configuration d), x ∈ X → y ∈ X →
      f k x = f k y → f (k + 1) x = f (k + 1) y := by
    intro k x y _ _ hfk
    change gStep (radSum (k + 1)).1 (f k x) = gStep (radSum (k + 1)).1 (f k y)
    rw [hfk]
  let C : ℕ := Fintype.card (Fin d → Fin 7)
  apply finite_index_cascade_reduces (C := C) X hX_meas hX_inv f hf_meas hf_shift hf_mono
  intro u huX huEq
  have hex_r : ∀ i : Fin (C + 1), ∃ r : ℕ, ∃ a b : Fin d → ℕ,
      (∀ j : Fin d, a j ≤ r ∧ b j ≤ r) ∧ ∀ t : Fin d → ℕ, u 0 (t + a) = u i (t + b) := by
    intro i
    rcases huEq 0 i with ⟨a, b, hab⟩
    let r : ℕ := max (Finset.univ.sup a) (Finset.univ.sup b)
    refine ⟨r, a, b, fun j => ⟨?_, ?_⟩, hab⟩
    · exact le_trans (Finset.le_sup (f := a) (Finset.mem_univ j)) (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := b) (Finset.mem_univ j)) (le_max_right _ _)
  choose rOf hrOf using hex_r
  let k : ℕ := Finset.univ.sup rOf
  have hk_disp : ∀ i : Fin (C + 1),
      ∃ a b : Fin d → ℕ, (∀ j : Fin d, a j < (radSum (k + 1)).1.val ∧ b j < (radSum (k + 1)).1.val) ∧
        ∀ t : Fin d → ℕ, f k (u 0) (t + a) = f k (u i) (t + b) := by
    intro i
    have h0 := shiftLe_symm (hf_disp k (u 0) (huX 0))
    rcases hrOf i with ⟨a0, b0, hab0, heq0⟩
    have hmid : ∃ a b : Fin d → ℕ, (∀ j : Fin d, a j ≤ k ∧ b j ≤ k) ∧
        ∀ t : Fin d → ℕ, u 0 (t + a) = u i (t + b) := by
      refine ⟨a0, b0, fun j => ?_, heq0⟩
      have hrk : rOf i ≤ k := Finset.le_sup (f := rOf) (Finset.mem_univ i)
      exact ⟨le_trans (hab0 j).1 hrk, le_trans (hab0 j).2 hrk⟩
    have hi := hf_disp k (u i) (huX i)
    rcases shiftLe_trans (shiftLe_trans h0 hmid) hi with ⟨a, b, hab, heq⟩
    refine ⟨a, b, fun j => ?_, heq⟩
    have hrad_val : (radSum (k + 1)).1.val = 2 * (radSum k).2 + k + 2 := rfl
    rw [hrad_val]
    have h1 := (hab j).1
    have h2 := (hab j).2
    omega
  rcases hg_ball (radSum (k + 1)).1 (f k (u 0)) (hf_inX k (u 0) (huX 0)) with ⟨qFn, hqFn⟩
  have hlt_card : Fintype.card (Fin d → Fin 7) < Fintype.card (Fin (C + 1)) := by
    dsimp [C]; simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (C + 1) => qFn (f k (u i))) hlt_card with
    ⟨i, j, hne, hq_eq⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · refine ⟨i, j, hij, k + 1, ?_⟩
    exact hqFn (f k (u i)) (f k (u j)) (hf_inX k (u i) (huX i)) (hf_inX k (u j) (huX j))
      (hk_disp i) (hk_disp j) hq_eq
  · refine ⟨j, i, hji, k + 1, ?_⟩
    exact hqFn (f k (u j)) (f k (u i)) (hf_inX k (u j) (huX j)) (hf_inX k (u i) (huX i))
      (hk_disp j) (hk_disp i) hq_eq.symm

/-! ### Section 5: Tame/Wild graph-coloring synthesis, complete unconditional solution for `d = 1`
    (Dougherty-Jackson-Kechris 1994 / KST 1999), and main reduction theorem -/

/-- Helper: binary invariant measurable union of two complementary/covering pieces. -/
lemma binary_invariant_union_reduces {d : ℕ}
    (A₁ A₂ : Set (Configuration d))
    (hMeas₁ : MeasurableSet A₁) (hMeas₂ : MeasurableSet A₂)
    (hInv₁ : ∀ x y : Configuration d, x ∈ A₁ → ShiftEquivalent x y → y ∈ A₁)
    (hInv₂ : ∀ x y : Configuration d, x ∈ A₂ → ShiftEquivalent x y → y ∈ A₂)
    (hRed₁ : ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ A₁ → y ∈ A₁ →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)))
    (hRed₂ : ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ A₂ → y ∈ A₂ →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y))) :
    ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ A₁ ∪ A₂ → y ∈ A₁ ∪ A₂ →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
  let seqA : ℕ → Set (Configuration d) := fun n => if n = 0 then A₁ else A₂
  have hMeas : ∀ n : ℕ, MeasurableSet (seqA n) := by
    intro n; by_cases hn : n = 0 <;> simp [seqA, hn, hMeas₁, hMeas₂]
  have hInv : ∀ (n : ℕ) (x y : Configuration d), x ∈ seqA n → ShiftEquivalent x y → y ∈ seqA n := by
    intro n x y hx hxy
    by_cases hn : n = 0
    · subst hn; exact hInv₁ x y hx hxy
    · simp only [seqA, hn, ite_false] at hx ⊢; exact hInv₂ x y hx hxy
  have hRed : ∀ n : ℕ, ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ seqA n → y ∈ seqA n →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; dsimp [seqA]; exact hRed₁
    · dsimp [seqA]; rw [if_neg hn]; exact hRed₂
  rcases countable_invariant_union_reduces seqA hMeas hInv hRed with ⟨f, hf_meas, hf_spec⟩
  have hunion : (⋃ n : ℕ, seqA n) = A₁ ∪ A₂ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · subst h0; exact Or.inl hn
      · simp only [seqA, h0, ite_false] at hn; exact Or.inr hn
    · rintro (h1 | h2)
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
  rw [hunion] at hf_spec
  exact ⟨f, hf_meas, hf_spec⟩

/-- Schneider Corollary 5.6 + Corollary 5.10 (`cor:main` + `cor:final`): if for every radius
`n ≥ 1`, the free part admits a `ShiftEquivalent`-invariant measurable wild set `W_n` whose tame
complement has finite Borel chromatic number on the distance-`n` shift graph and on which
`ShiftEquivalent` reduces measurably to `TailEquivalent`, then `ShiftEquivalent` on the entire
free part Borel-reduces to `TailEquivalent`. -/
lemma tame_wild_free_reduces (d : ℕ)
    (hTW : ∀ n : ℕ, 1 ≤ n →
      ∃ (K : ℕ) (W : Set (Configuration d)) (c : Configuration d → Fin K)
        (fW : Configuration d → (ℕ → ℕ → Bool)),
        MeasurableSet W ∧ Measurable c ∧ Measurable fW ∧
        (∀ x y : Configuration d, x ∈ W → ShiftEquivalent x y → y ∈ W) ∧
        (∀ x y : Configuration d,
          (∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, x (k + u) = x (k + v)) → u = v) →
          (∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, y (k + u) = y (k + v)) → u = v) →
          x ∉ W → y ∉ W →
          (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < n ∧ b i < n) ∧ a ≠ b ∧
            ∀ k : Fin d → ℕ, x (k + a) = y (k + b)) → c x ≠ c y) ∧
        (∀ x y : Configuration d, x ∈ W → y ∈ W →
          (ShiftEquivalent x y ↔ TailEquivalent (fW x) (fW y)))) :
    let FreeSet : Set (Configuration d) :=
      {x : Configuration d | ∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, x (k + u) = x (k + v)) → u = v}
    ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ FreeSet → y ∈ FreeSet →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
  intro FreeSet
  have hFree_eq : FreeSet =
      {x : Configuration d |
        ∃ u v : Fin d → ℕ, u ≠ v ∧ ∀ k : Fin d → ℕ, x (k + u) = x (k + v)}ᶜ := by
    ext x
    simp only [FreeSet, Set.mem_compl_iff, Set.mem_ofPred]
    constructor
    · rintro hx ⟨u, v, huv, heq⟩; exact huv (hx u v heq)
    · intro hx u v heq
      by_contra huv
      exact hx ⟨u, v, huv, heq⟩
  have hFree_meas : MeasurableSet FreeSet := by
    rw [hFree_eq]; exact (measurableSet_periodic d).compl
  have hFree_inv : ∀ x y : Configuration d, x ∈ FreeSet → ShiftEquivalent x y → y ∈ FreeSet :=
    fun _ _ hx hxy => free_shiftEquivalent_imp hx hxy
  choose Kn Wn cn fWn hWn_meas hcn_meas hfWn_meas hWn_inv hcn_col hfWn_red using
    fun (m : ℕ) => hTW (m + 1) (Nat.succ_pos m)
  let Wall : Set (Configuration d) := ⋃ m : ℕ, (FreeSet ∩ Wn m)
  let Xtame : Set (Configuration d) := FreeSet \ (⋃ m : ℕ, Wn m)
  have hWall_meas : MeasurableSet Wall :=
    MeasurableSet.iUnion (fun m => hFree_meas.inter (hWn_meas m))
  have hXtame_meas : MeasurableSet Xtame :=
    hFree_meas.diff (MeasurableSet.iUnion hWn_meas)
  have hWall_inv : ∀ x y : Configuration d, x ∈ Wall → ShiftEquivalent x y → y ∈ Wall := by
    intro x y hx hxy
    rcases Set.mem_iUnion.mp hx with ⟨m, hxmF, hxmW⟩
    exact Set.mem_iUnion.mpr ⟨m, hFree_inv x y hxmF hxy, hWn_inv m x y hxmW hxy⟩
  have hXtame_inv : ∀ x y : Configuration d, x ∈ Xtame → ShiftEquivalent x y → y ∈ Xtame := by
    intro x y ⟨hxF, hxNotW⟩ hxy
    refine ⟨hFree_inv x y hxF hxy, ?_⟩
    intro hyW
    rcases Set.mem_iUnion.mp hyW with ⟨m, hymW⟩
    exact hxNotW (Set.mem_iUnion.mpr ⟨m, hWn_inv m y x hymW (shiftEquivalent_symm hxy)⟩)
  -- Wild union reduces to `TailEquivalent`
  have hWall_red : ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ Wall → y ∈ Wall →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
    refine countable_invariant_union_reduces (fun m => FreeSet ∩ Wn m)
      (fun m => hFree_meas.inter (hWn_meas m))
      (fun m x y ⟨hxF, hxW⟩ hxy => ⟨hFree_inv x y hxF hxy, hWn_inv m x y hxW hxy⟩)
      (fun m => ⟨fWn m, hfWn_meas m, fun x y hx hy => hfWn_red m x y hx.2 hy.2⟩)
  -- Tame intersection reduces to `TailEquivalent` via marker sets + cascade
  have hXtame_3n : ∀ n : ℕ, 1 ≤ n →
      ∃ Z : Set (Configuration d), Z ⊆ Xtame ∧ MeasurableSet Z ∧
        (∀ z z' : Configuration d, z ∈ Z → z' ∈ Z →
          (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < n ∧ b i < n) ∧
            ∀ k : Fin d → ℕ, z (k + a) = z' (k + b)) →
          (fun k => z (k + fun _ => n)) = (fun k => z' (k + fun _ => n))) ∧
        (∀ x : Configuration d, x ∈ Xtame →
          ∃ u : Fin d → ℕ, (∀ i : Fin d, u i < 3 * n) ∧ (fun k => x (k + u)) ∈ Z) := by
    intro n hn
    let m : ℕ := n - 1
    have hm_eq : m + 1 = n := Nat.sub_add_cancel hn
    have hc_tame : ∀ x y : Configuration d, x ∈ Xtame → y ∈ Xtame →
        (∃ a b : Fin d → ℕ, (∀ i : Fin d, a i < n ∧ b i < n) ∧ a ≠ b ∧
          ∀ k : Fin d → ℕ, x (k + a) = y (k + b)) → cn m x ≠ cn m y := by
      intro x y ⟨hxF, hxNW⟩ ⟨hyF, hyNW⟩ hedge
      have hxNotWm : x ∉ Wn m := fun h => hxNW (Set.mem_iUnion.mpr ⟨m, h⟩)
      have hyNotWm : y ∉ Wn m := fun h => hyNW (Set.mem_iUnion.mpr ⟨m, h⟩)
      exact hcn_col m x y hxF hyF hxNotWm hyNotWm (hm_eq ▸ hedge)
    rcases marker_of_finite_coloring hn hXtame_meas hXtame_inv (cn m) (hcn_meas m) hc_tame with
      ⟨q, Y, hq, hY_sub, hY_meas, hY_sparse, hY_dense⟩
    exact marker_refine_to_3p hn hq hXtame_meas hXtame_inv (fun x hx => hx.1)
      hY_sub hY_meas hY_sparse hY_dense
  let Zseq : ℕ → Set (Configuration d) := fun n =>
    if hn : 1 ≤ n then Classical.choose (hXtame_3n n hn) else ∅
  have hXtame_red : ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration d, x ∈ Xtame → y ∈ Xtame →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
    refine regular_3n_reduces hXtame_meas hXtame_inv Zseq
      (fun n hn => by dsimp [Zseq]; rw [dif_pos hn]; exact (Classical.choose_spec (hXtame_3n n hn)).2.1)
      (fun n hn => by dsimp [Zseq]; rw [dif_pos hn]; exact (Classical.choose_spec (hXtame_3n n hn)).2.2.1)
      (fun n hn => by dsimp [Zseq]; rw [dif_pos hn]; exact (Classical.choose_spec (hXtame_3n n hn)).2.2.2)
  rcases binary_invariant_union_reduces Xtame Wall hXtame_meas hWall_meas hXtame_inv hWall_inv
    hXtame_red hWall_red with ⟨f, hf_meas, hf_spec⟩
  have hcov : FreeSet ⊆ Xtame ∪ Wall := by
    intro x hxF
    rcases Classical.em (x ∈ ⋃ m : ℕ, Wn m) with hxW | hxW
    · rcases Set.mem_iUnion.mp hxW with ⟨m, hxm⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, hxF, hxm⟩)
    · exact Or.inl ⟨hxF, hxW⟩
  exact ⟨f, hf_meas, fun x y hx hy => hf_spec x y (hcov hx) (hcov hy)⟩

/-- Kechris-Solecki-Todorcevic block-parity coloring on `Free 1` (KST Proposition 5.2): for any
step `m ≥ 1`, there is a measurable finite coloring separating every free 1D configuration `u` from
its `m`-shift. -/
lemma kst_block_coloring_1d (m : ℕ) (hm : 1 ≤ m) :
    ∃ col : Configuration 1 → Fin (Fintype.card (Option (Fin m → Bool))),
      Measurable col ∧
      ∀ u : Configuration 1,
        (∀ a b : Fin 1 → ℕ, (∀ k : Fin 1 → ℕ, u (k + a) = u (k + b)) → a = b) →
        col u ≠ col (fun k => u (k + fun _ => m)) := by
  let blk : Configuration 1 → ℕ → (Fin m → Bool) :=
    fun u j r => u (fun _ => j * m + r.val)
  have hblk_meas : ∀ j : ℕ, Measurable (fun u : Configuration 1 => blk u j) := by
    intro j
    rw [measurable_pi_iff]
    intro r
    exact measurable_pi_apply (fun _ => j * m + r.val)
  let diffPred : ℕ → Configuration 1 → Prop := fun j u => blk u (j + 1) ≠ blk u 0
  have hdiff_meas : ∀ j : ℕ, MeasurableSet {u : Configuration 1 | diffPred j u} := by
    intro j
    exact (measurableSet_eq_countable (hblk_meas (j + 1)) (hblk_meas 0)).compl
  let idxFn : Configuration 1 → ℕ :=
    fun u => if h : ∃ j : ℕ, diffPred j u then Nat.find h else 0
  have hidx_meas : Measurable idxFn := measurable_natFind diffPred hdiff_meas
  let rawCol : Configuration 1 → Option (Fin m → Bool) :=
    fun u => if idxFn u % 2 = 0 then some (blk u 0) else none
  let encOpt : Option (Fin m → Bool) ≃ Fin (Fintype.card (Option (Fin m → Bool))) :=
    Fintype.equivFin (Option (Fin m → Bool))
  let col : Configuration 1 → Fin (Fintype.card (Option (Fin m → Bool))) :=
    fun u => encOpt (rawCol u)
  have hcol_meas : Measurable col := by
    apply measurable_of_levelSets
    intro b
    have hpre : {u : Configuration 1 | col u = b} =
        {u : Configuration 1 | rawCol u = encOpt.symm b} := by
      ext u
      simp only [col, Set.mem_ofPred]
      exact ⟨fun h => by rw [← h, encOpt.symm_apply_apply],
        fun h => by rw [h, encOpt.apply_symm_apply]⟩
    rw [hpre]
    cases encOpt.symm b with
    | none =>
      have hset : {u : Configuration 1 | rawCol u = none} =
          ⋃ r : ℕ, if r % 2 = 0 then ∅ else {u : Configuration 1 | idxFn u = r} := by
        ext u
        simp only [rawCol, Set.mem_ofPred, Set.mem_iUnion]
        constructor
        · intro hu
          by_cases hr : idxFn u % 2 = 0
          · simp [hr] at hu
          · exact ⟨idxFn u, by simp [hr]⟩
        · rintro ⟨r, hr⟩
          by_cases hev : r % 2 = 0
          · rw [if_pos hev] at hr; exact False.elim hr
          · simp only [hev, ite_false, Set.mem_ofPred] at hr
            simp [hr, hev]
      rw [hset]
      refine MeasurableSet.iUnion (fun r => ?_)
      by_cases hev : r % 2 = 0
      · rw [if_pos hev]; exact MeasurableSet.empty
      · rw [if_neg hev]; exact measurableSet_eq_countable hidx_meas measurable_const
    | some pat =>
      have hset : {u : Configuration 1 | rawCol u = some pat} =
          {u : Configuration 1 | blk u 0 = pat} ∩
          ⋃ r : ℕ, if r % 2 = 0 then {u : Configuration 1 | idxFn u = r} else ∅ := by
        ext u
        simp only [rawCol, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · intro hu
          by_cases hr : idxFn u % 2 = 0
          · simp only [hr, ite_true, Option.some.injEq] at hu
            exact ⟨hu, idxFn u, by simp [hr]⟩
          · simp [hr] at hu
        · rintro ⟨hpat, r, hr⟩
          by_cases hev : r % 2 = 0
          · simp only [hev, ite_true, Set.mem_ofPred] at hr
            simp [hr, hev, hpat]
          · rw [if_neg hev] at hr; exact False.elim hr
      rw [hset]
      refine (measurableSet_eq_countable (hblk_meas 0) measurable_const).inter (MeasurableSet.iUnion (fun r => ?_))
      by_cases hev : r % 2 = 0
      · rw [if_pos hev]; exact measurableSet_eq_countable hidx_meas measurable_const
      · rw [if_neg hev]; exact MeasurableSet.empty
  refine ⟨col, hcol_meas, fun u hu_free heq_col => ?_⟩
  have heq_raw : rawCol u = rawCol (fun k => u (k + fun _ => m)) := encOpt.injective heq_col
  revert heq_raw
  let v : Configuration 1 := fun k => u (k + fun _ => m)
  change rawCol u ≠ rawCol v
  have hblk_v : ∀ j : ℕ, blk v j = blk u (j + 1) := by
    intro j
    funext r
    dsimp [blk, v]
    congr 1
    funext _
    dsimp
    have : (j + 1) * m + r.val = j * m + r.val + m := by ring
    omega
  -- `u ∈ Free 1` implies `∃ j, diffPred j u`
  have hex_u : ∃ j : ℕ, diffPred j u := by
    rcases Classical.em (∃ j : ℕ, diffPred j u) with hex | hall
    · exact hex
    · exfalso
      push Not at hall
      have hall_j : ∀ j : ℕ, blk u j = blk u 0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j _ =>
          by_contra hne
          exact hall j hne
      have hm_per : ∀ k : Fin 1 → ℕ, u (k + fun _ => m) = u k := by
        intro k
        let t : ℕ := k 0
        have hdiv : (t / m) * m + t % m = t := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod t m
        have hk_eq : k = (fun _ => (t / m) * m + t % m) := by
          funext i
          rw [Subsingleton.elim i 0]
          exact hdiv.symm
        have hk_m_eq : k + (fun _ => m) = (fun _ => (t / m + 1) * m + t % m) := by
          funext i
          rw [Subsingleton.elim i 0]
          dsimp [t] at hdiv ⊢
          have h2 : (k 0 / m + 1) * m = (k 0 / m) * m + m := Nat.succ_mul (k 0 / m) m
          omega
        let rFin : Fin m := ⟨t % m, Nat.mod_lt t hm⟩
        have h1 : u (k + fun _ => m) = blk u (t / m + 1) rFin := by
          dsimp [blk, rFin]; rw [hk_m_eq]
        have h2 : u k = blk u (t / m) rFin := by
          dsimp [blk, rFin]; rw [hk_eq]
        rw [h1, h2, hall_j (t / m + 1), hall_j (t / m)]
      have h0m := hu_free (fun _ => m) 0 (fun k => by rw [add_zero]; exact hm_per k)
      have hm0 := congr_fun h0m 0
      dsimp at hm0
      omega
  rcases Classical.em (blk u 1 ≠ blk u 0) with h0 | h0
  · have hidx0 : idxFn u = 0 := by
      apply Nat.le_zero.mp
      exact natFindDite_min' (P := fun j => diffPred j u) h0
    have hcol_u : rawCol u = some (blk u 0) := by dsimp [rawCol]; rw [hidx0]; rfl
    rw [hcol_u]
    by_cases hvev : idxFn v % 2 = 0
    · have hcol_v : rawCol v = some (blk v 0) := by dsimp [rawCol]; rw [if_pos hvev]
      rw [hcol_v, hblk_v 0]
      intro heq
      exact h0 (Option.some.inj heq).symm
    · have hcol_v : rawCol v = none := by dsimp [rawCol]; rw [if_neg hvev]
      rw [hcol_v]
      simp
  · push Not at h0
    have hspec_u : diffPred (idxFn u) u := natFindDite_spec hex_u
    have hidx_pos : 1 ≤ idxFn u := by
      by_contra hlt1
      have hz : idxFn u = 0 := by omega
      rw [hz] at hspec_u
      exact hspec_u h0
    let t : ℕ := idxFn u - 1
    have ht_eq : idxFn u = t + 1 := by omega
    have hdiff_tv : diffPred t v := by
      dsimp [diffPred]
      rw [hblk_v (t + 1), hblk_v 0, h0]
      rw [← ht_eq]
      exact hspec_u
    have hex_v : ∃ j : ℕ, diffPred j v := ⟨t, hdiff_tv⟩
    have hidx_v_le : idxFn v ≤ t := natFindDite_min' hdiff_tv
    have ht_le_idx_v : t ≤ idxFn v := by
      by_contra hlt
      have hspec_v : diffPred (idxFn v) v := natFindDite_spec hex_v
      dsimp [diffPred] at hspec_v
      rw [hblk_v (idxFn v + 1), hblk_v 0, h0] at hspec_v
      have hmin_u : idxFn u ≤ idxFn v + 1 := natFindDite_min' hspec_v
      omega
    have hidx_v : idxFn v = t := le_antisymm hidx_v_le ht_le_idx_v
    by_cases htev : t % 2 = 0
    · have hu_odd : idxFn u % 2 ≠ 0 := by rw [ht_eq]; omega
      have hv_ev : idxFn v % 2 = 0 := by rw [hidx_v]; exact htev
      dsimp [rawCol]
      rw [if_neg hu_odd, if_pos hv_ev]
      simp
    · have hu_ev : idxFn u % 2 = 0 := by rw [ht_eq]; omega
      have hv_odd : idxFn v % 2 ≠ 0 := by rw [hidx_v]; exact htev
      dsimp [rawCol]
      rw [if_pos hu_ev, if_neg hv_odd]
      simp

/-- Theorem G (Dougherty-Jackson-Kechris 1994, Theorem 8.1): Complete unconditional proof of
Schneider's Conjecture 1.1 for `d = 1`. -/
lemma d1_shiftEquivalent_reduces :
    ∃ f : Configuration 1 → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration 1, ShiftEquivalent x y ↔ TailEquivalent (f x) (f y) := by
  -- 1. Free part of `Configuration 1` via `tame_wild_free_reduces` with `W = ∅`
  have hFree1 : ∃ f : Configuration 1 → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : Configuration 1,
        (∀ u v : Fin 1 → ℕ, (∀ k : Fin 1 → ℕ, x (k + u) = x (k + v)) → u = v) →
        (∀ u v : Fin 1 → ℕ, (∀ k : Fin 1 → ℕ, y (k + u) = y (k + v)) → u = v) →
        (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
    apply tame_wild_free_reduces 1
    intro n hn
    choose colFn hcol_meas hcol_sep using
      fun (m : Fin n) => kst_block_coloring_1d (m.val + 1) (Nat.succ_pos m.val)
    let ColTuple := ∀ m : Fin n, Fin (Fintype.card (Option (Fin (m.val + 1) → Bool)))
    let K : ℕ := Fintype.card ColTuple
    let encTuple : ColTuple ≃ Fin K := Fintype.equivFin ColTuple
    let tupFn : Configuration 1 → ColTuple :=
      fun x m => colFn m (fun k => x (k + fun _ => n))
    have htup_meas : Measurable tupFn := by
      rw [measurable_pi_iff]
      intro m
      exact (hcol_meas m).comp (measurable_shift (fun _ => n))
    let c : Configuration 1 → Fin K := fun x => encTuple (tupFn x)
    have hc_meas : Measurable c := by
      apply measurable_of_levelSets
      intro b
      have hset : {x : Configuration 1 | c x = b} =
          {x : Configuration 1 | tupFn x = encTuple.symm b} := by
        ext x
        simp only [c, Set.mem_ofPred]
        exact ⟨fun h => by rw [← h, encTuple.symm_apply_apply],
          fun h => by rw [h, encTuple.apply_symm_apply]⟩
      rw [hset]
      exact measurableSet_eq_countable htup_meas measurable_const
    refine ⟨K, ∅, c, fun _ _ _ => false, MeasurableSet.empty, hc_meas, measurable_const,
      fun _ _ hx => False.elim hx, ?_, fun _ _ hx => False.elim hx⟩
    intro x y hxF hyF _ _ ⟨a, b, hab, hne, heq⟩ hc_eq
    have htup_eq : tupFn x = tupFn y := encTuple.injective hc_eq
    have ha_ne_b : a 0 ≠ b 0 := by
      intro h0
      apply hne
      funext i; rw [Subsingleton.elim i 0]; exact h0
    rcases lt_or_gt_of_ne ha_ne_b with hlt | hgt
    · let m0 : Fin n := ⟨b 0 - a 0 - 1, by have := (hab 0).2; omega⟩
      have hm0_val : m0.val + 1 = b 0 - a 0 := by dsimp [m0]; omega
      have hny_free : ∀ u v : Fin 1 → ℕ,
          (∀ k : Fin 1 → ℕ, (fun t => y (t + fun _ => n)) (k + u) =
            (fun t => y (t + fun _ => n)) (k + v)) → u = v :=
        free_shiftEquivalent_imp (x := y) (y := fun t => y (t + fun _ => n)) hyF
          ⟨fun _ => n, 0, fun k => by dsimp; rw [add_zero]⟩
      have hstep : (fun k : Fin 1 → ℕ => x (k + fun _ => n)) =
          (fun k : Fin 1 → ℕ => (fun t => y (t + fun _ => n)) (k + fun _ => m0.val + 1)) := by
        funext k
        have h1 := heq (k + fun _ => n - a 0)
        have hl : k + (fun _ : Fin 1 => n - a 0) + a = k + (fun _ => n) := by
          funext i; rw [Subsingleton.elim i 0]; have := (hab 0).1; dsimp; omega
        have hr : k + (fun _ : Fin 1 => n - a 0) + b =
            k + (fun _ => m0.val + 1) + (fun _ => n) := by
          funext i; rw [Subsingleton.elim i 0]; have := (hab 0).1; have := hm0_val; dsimp; omega
        rw [hl, hr] at h1
        exact h1
      have hcol_m0 := congr_fun htup_eq m0
      dsimp [tupFn] at hcol_m0
      rw [hstep] at hcol_m0
      exact hcol_sep m0 (fun t => y (t + fun _ => n)) hny_free hcol_m0.symm
    · let m0 : Fin n := ⟨a 0 - b 0 - 1, by have := (hab 0).1; omega⟩
      have hm0_val : m0.val + 1 = a 0 - b 0 := by dsimp [m0]; omega
      have hnx_free : ∀ u v : Fin 1 → ℕ,
          (∀ k : Fin 1 → ℕ, (fun t => x (t + fun _ => n)) (k + u) =
            (fun t => x (t + fun _ => n)) (k + v)) → u = v :=
        free_shiftEquivalent_imp (x := x) (y := fun t => x (t + fun _ => n)) hxF
          ⟨fun _ => n, 0, fun k => by dsimp; rw [add_zero]⟩
      have hstep : (fun k : Fin 1 → ℕ => y (k + fun _ => n)) =
          (fun k : Fin 1 → ℕ => (fun t => x (t + fun _ => n)) (k + fun _ => m0.val + 1)) := by
        funext k
        have h1 := (heq (k + fun _ => n - b 0)).symm
        have hl : k + (fun _ : Fin 1 => n - b 0) + b = k + (fun _ => n) := by
          funext i; rw [Subsingleton.elim i 0]; have := (hab 0).2; dsimp; omega
        have hr : k + (fun _ : Fin 1 => n - b 0) + a =
            k + (fun _ => m0.val + 1) + (fun _ => n) := by
          funext i; rw [Subsingleton.elim i 0]; have := (hab 0).2; have := hm0_val; dsimp; omega
        rw [hl, hr] at h1
        exact h1
      have hcol_m0 := congr_fun htup_eq m0
      dsimp [tupFn] at hcol_m0
      rw [hstep] at hcol_m0
      exact hcol_sep m0 (fun t => x (t + fun _ => n)) hnx_free hcol_m0
  -- 2. Periodic part of `Configuration 1`: every 1D periodic configuration is `BoxPeriodic`!
  have hPer1_box : ∀ z : Configuration 1,
      (∃ u v : Fin 1 → ℕ, u ≠ v ∧ ∀ k : Fin 1 → ℕ, z (k + u) = z (k + v)) →
      (∀ i : Fin 1, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin 1 → ℕ,
        ∀ k : Fin 1 → ℕ, z (k + c + Pi.single i p) = z (k + c)) := by
    rintro z ⟨u, v, huv, heq⟩ i
    rw [Subsingleton.elim i 0]
    have h0ne : u 0 ≠ v 0 := by
      intro h0; apply huv; funext j; rw [Subsingleton.elim j 0]; exact h0
    rcases lt_or_gt_of_ne h0ne with hlt | hgt
    · refine ⟨v 0 - u 0, by omega, u, fun k => ?_⟩
      have hvec : k + u + Pi.single 0 (v 0 - u 0) = k + v := by
        funext j; rw [Subsingleton.elim j 0]; simp; omega
      rw [hvec]; exact (heq k).symm
    · refine ⟨u 0 - v 0, by omega, v, fun k => ?_⟩
      have hvec : k + v + Pi.single 0 (u 0 - v 0) = k + u := by
        funext j; rw [Subsingleton.elim j 0]; simp; omega
      rw [hvec]; exact heq k
  rcases boxPeriodic_reduces 1 with ⟨fPer, hfPer_meas, hfPer_spec⟩
  let PerSet1 : Set (Configuration 1) :=
    {x : Configuration 1 | ∃ u v : Fin 1 → ℕ, u ≠ v ∧ ∀ k : Fin 1 → ℕ, x (k + u) = x (k + v)}
  let FreeSet1 : Set (Configuration 1) := PerSet1ᶜ
  have hPer_meas : MeasurableSet PerSet1 := measurableSet_periodic 1
  have hPer_inv : ∀ x y : Configuration 1, x ∈ PerSet1 → ShiftEquivalent x y → y ∈ PerSet1 := by
    intro x y hx hxy
    rcases Classical.em (y ∈ PerSet1) with hyPer | hyNot
    · exact hyPer
    · exfalso
      have hyF : ∀ u v : Fin 1 → ℕ, (∀ k : Fin 1 → ℕ, y (k + u) = y (k + v)) → u = v := by
        intro u v heq; by_contra huv; exact hyNot ⟨u, v, huv, heq⟩
      have hxF := free_shiftEquivalent_imp hyF (shiftEquivalent_symm hxy)
      rcases hx with ⟨u, v, huv, heq⟩
      exact huv (hxF u v heq)
  have hFree_inv : ∀ x y : Configuration 1, x ∈ FreeSet1 → ShiftEquivalent x y → y ∈ FreeSet1 := by
    intro x y hxF hxy hyPer
    exact hxF (hPer_inv y x hyPer (shiftEquivalent_symm hxy))
  rcases hFree1 with ⟨fFr, hfFr_meas, hfFr_spec⟩
  rcases binary_invariant_union_reduces FreeSet1 PerSet1 hPer_meas.compl hPer_meas
    hFree_inv hPer_inv
    ⟨fFr, hfFr_meas, fun x y hx hy => hfFr_spec x y
      (fun u v heq => by by_contra huv; exact hx ⟨u, v, huv, heq⟩)
      (fun u v heq => by by_contra huv; exact hy ⟨u, v, huv, heq⟩)⟩
    ⟨fPer, hfPer_meas, fun x y hx hy => hfPer_spec x y (hPer1_box x hx) (hPer1_box y hy)⟩ with
    ⟨f, hf_meas, hf_spec⟩
  refine ⟨f, hf_meas, fun x y => ?_⟩
  have hx_mem : x ∈ FreeSet1 ∪ PerSet1 := by
    rcases Classical.em (x ∈ PerSet1) with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx
  have hy_mem : y ∈ FreeSet1 ∪ PerSet1 := by
    rcases Classical.em (y ∈ PerSet1) with hy | hy
    · exact Or.inr hy
    · exact Or.inl hy
  exact hf_spec x y hx_mem hy_mem

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_20267.main := by
  intro h1 h2 d hd
  by_cases hd1 : d = 1
  · subst hd1
    exact d1_shiftEquivalent_reduces
  · have hd2 : 2 ≤ d := by omega
    -- Partition `Configuration d` into 3 `ShiftEquivalent`-invariant measurable strata:
    -- `FreeSet`, `BoxPerSet`, and `PartPerSet = PerSet \ BoxPerSet`!
    let PerSet : Set (Configuration d) :=
      {x : Configuration d | ∃ u v : Fin d → ℕ, u ≠ v ∧ ∀ k : Fin d → ℕ, x (k + u) = x (k + v)}
    let FreeSet : Set (Configuration d) := PerSetᶜ
    let BoxSet : Set (Configuration d) :=
      {x : Configuration d | ∀ i : Fin d, ∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin d → ℕ,
        ∀ k : Fin d → ℕ, x (k + c + Pi.single i p) = x (k + c)}
    let PartSet : Set (Configuration d) := PerSet \ BoxSet
    have hPer_meas : MeasurableSet PerSet := measurableSet_periodic d
    have hFree_meas : MeasurableSet FreeSet := hPer_meas.compl
    have hBox_meas : MeasurableSet BoxSet := measurableSet_boxPeriodic d
    have hPart_meas : MeasurableSet PartSet := hPer_meas.diff hBox_meas
    have hPer_inv : ∀ x y : Configuration d, x ∈ PerSet → ShiftEquivalent x y → y ∈ PerSet := by
      intro x y hx hxy
      rcases Classical.em (y ∈ PerSet) with hyP | hyNot
      · exact hyP
      · exfalso
        have hyF : ∀ u v : Fin d → ℕ, (∀ k : Fin d → ℕ, y (k + u) = y (k + v)) → u = v := by
          intro u v heq; by_contra huv; exact hyNot ⟨u, v, huv, heq⟩
        have hxF := free_shiftEquivalent_imp hyF (shiftEquivalent_symm hxy)
        rcases hx with ⟨u, v, huv, heq⟩
        exact huv (hxF u v heq)
    have hFree_inv : ∀ x y : Configuration d, x ∈ FreeSet → ShiftEquivalent x y → y ∈ FreeSet :=
      fun x y hxF hxy hyPer => hxF (hPer_inv y x hyPer (shiftEquivalent_symm hxy))
    have hBox_inv : ∀ x y : Configuration d, x ∈ BoxSet → ShiftEquivalent x y → y ∈ BoxSet := by
      intro x y hx hxy i
      rcases hx i with ⟨p, hp, hc⟩
      exact ⟨p, hp, axisPer_invariant hxy hc⟩
    have hPart_inv : ∀ x y : Configuration d, x ∈ PartSet → ShiftEquivalent x y → y ∈ PartSet := by
      intro x y ⟨hxP, hxNB⟩ hxy
      exact ⟨hPer_inv x y hxP hxy, fun hyB => hxNB (hBox_inv y x hyB (shiftEquivalent_symm hxy))⟩
    -- Stratum 1: `FreeSet` via `tame_wild_free_reduces` + `H1`
    have hFree_red : ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
        ∀ x y : Configuration d, x ∈ FreeSet → y ∈ FreeSet →
          (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) := by
      rcases tame_wild_free_reduces d (fun n hn => by
        rcases h1 d hd2 n hn with ⟨K, W, c, fW, hWm, hcm, hfWm, hWinv, _, hcol, hred⟩
        exact ⟨K, W, c, fW, hWm, hcm, hfWm, hWinv, hcol, hred⟩) with ⟨fF, hfFm, hfFs⟩
      refine ⟨fF, hfFm, fun x y hx hy => hfFs x y ?_ ?_⟩
      · intro u v heq; by_contra huv; exact hx ⟨u, v, huv, heq⟩
      · intro u v heq; by_contra huv; exact hy ⟨u, v, huv, heq⟩
    -- Stratum 2: `BoxSet` via `boxPeriodic_reduces`
    rcases boxPeriodic_reduces d with ⟨fB, hfBm, hfBs⟩
    have hBox_red : ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
        ∀ x y : Configuration d, x ∈ BoxSet → y ∈ BoxSet →
          (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) :=
      ⟨fB, hfBm, fun x y hx hy => hfBs x y hx hy⟩
    -- Stratum 3: `PartSet` via `H2`
    rcases h2 d hd2 with ⟨fP, hfPm, hfPs⟩
    have hPart_red : ∃ f : Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
        ∀ x y : Configuration d, x ∈ PartSet → y ∈ PartSet →
          (ShiftEquivalent x y ↔ TailEquivalent (f x) (f y)) :=
      ⟨fP, hfPm, fun x y hx hy => hfPs x y hx.1 hx.2 hy.1 hy.2⟩
    -- Combine `BoxSet` and `PartSet` (which cover `BoxSet ∪ PerSet`), then combine with `FreeSet`!
    rcases binary_invariant_union_reduces BoxSet PartSet hBox_meas hPart_meas hBox_inv hPart_inv
      hBox_red hPart_red with ⟨fBP, hfBPm, hfBPs⟩
    rcases binary_invariant_union_reduces FreeSet (BoxSet ∪ PartSet)
      hFree_meas (hBox_meas.union hPart_meas) hFree_inv
      (fun x y hx hxy => by
        rcases hx with hxB | hxP
        · exact Or.inl (hBox_inv x y hxB hxy)
        · exact Or.inr (hPart_inv x y hxP hxy))
      hFree_red ⟨fBP, hfBPm, hfBPs⟩ with ⟨f, hfm, hfs⟩
    refine ⟨f, hfm, fun x y => ?_⟩
    have hmem : ∀ z : Configuration d, z ∈ FreeSet ∪ (BoxSet ∪ PartSet) := by
      intro z
      rcases Classical.em (z ∈ PerSet) with hzP | hzP
      · rcases Classical.em (z ∈ BoxSet) with hzB | hzB
        · exact Or.inr (Or.inl hzB)
        · exact Or.inr (Or.inr ⟨hzP, hzB⟩)
      · exact Or.inl hzP
    exact hfs x y (hmem x) (hmem y)

end OMA.R_arxiv_2611_20267_R1
