import OMAReductions.R_Erdos651_erdos_651_R1_H1_R1_H2_R1
import Mathlib

-- Derived from the merged proof of Erdos651.erdos_651.R1.H1.R1.H2.

/-! An exact proof of three-dimensional cups versus caps for an affine orthant. -/

/-
The three coordinate projections of a polyhedral orthant give three contraction
preorders. An antichain in one preorder contains a large planar line-free
family, where planar cups and caps provide the required witnesses.
-/

open scoped Affine EuclideanGeometry BigOperators


/- A finite Dilworth chain coloring from Hall's marriage theorem. -/

namespace OMA.Erdos651Dilworth

open Finset





end OMA.Erdos651Dilworth

/- Ordered cups and caps and the Erdős–Szekeres endpoint recurrence. -/

namespace OMA.Erdos651CupsCaps

open Finset

variable {V : Type}

/-- Successive triples have the given orientation. -/
def tripChain (r : V → V → V → Prop) : List V → Prop
  | x :: y :: z :: tail => r x y z ∧ tripChain r (y :: z :: tail)
  | _ => True

/-- A chain of (k) vertices, increasing in the first coordinate. -/
def HasChain (u : V → ℝ) (r : V → V → V → Prop) (S : Finset V) (k : ℕ) : Prop :=
  ∃ l : List V, l.length = k ∧ (∀ x ∈ l, x ∈ S) ∧
    l.Pairwise (fun x y => u x < u y) ∧ tripChain r l

private theorem append_two_of_length (l : List V) (h : 2 ≤ l.length) :
    ∃ (p : List V) (x y : V), l = p ++ [x,y] := by
  cases l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l y =>
    cases l using List.reverseRecOn with
    | nil => simp at h
    | append_singleton l x =>
      exact ⟨l,x,y,by simp [List.append_assoc]⟩

private theorem trip_snoc (r : V → V → V → Prop)
    (p : List V) (x y z : V) (h : tripChain r (p ++ [x,y]))
    (hy : r x y z) : tripChain r (p ++ [x,y,z]) := by
  induction p with
  | nil => simpa [tripChain] using hy
  | cons w l ih =>
    cases l with
    | nil =>
      simp [tripChain] at h ⊢
      exact ⟨h,hy⟩
    | cons v l =>
      cases l with
      | nil =>
        simp [tripChain] at h ⊢
        exact ⟨h.1,h.2,hy⟩
      | cons q l =>
        simp only [List.cons_append, tripChain] at h ⊢
        exact ⟨h.1,ih h.2⟩

private theorem sorted_snoc (u : V → ℝ) {p : List V} {x y : V}
    (h : (p ++ [x]).Pairwise (fun a b => u a < u b)) (hy : u x < u y) :
    (p ++ [x,y]).Pairwise (fun a b => u a < u b) := by
  have h' := List.pairwise_append.mp h
  apply List.pairwise_append.mpr
  refine ⟨h'.1, by simpa using hy, ?_⟩
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h'.2.2 a ha _ (by simp)
  · exact (h'.2.2 a ha x (by simp)).trans hy

private theorem has_two (u : V → ℝ) (r : V → V → V → Prop)
    {S : Finset V} (hU : Set.InjOn u (↑S : Set V)) (hS : 1 < S.card) :
    HasChain u r S 2 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hS
  rcases lt_or_gt_of_ne (fun h => hxy (hU hx hy h)) with huv | huv
  · refine ⟨[x,y],rfl,?_,by simpa using huv,by trivial⟩
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  · refine ⟨[y,x],rfl,?_,by simpa using huv,by trivial⟩
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hy
    · exact hx

private theorem endpoint_split (u : V → ℝ) (r : V → V → V → Prop)
    (a b : ℕ) (S : Finset V) (hplus : ¬ HasChain u r S (a + 3))
    (hminus : ¬ HasChain u (fun x y z => ¬r x y z) S (b + 3)) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ S.card = A.card + B.card ∧
      ¬ HasChain u r A (a + 2) ∧ ¬ HasChain u (fun x y z => ¬r x y z) B (b + 2) := by
  classical
  let Endpoint (x : V) : Prop := ∃ (p : List V) (y : V), (p ++ [y,x]).length = a + 2 ∧
      (∀ z ∈ p ++ [y,x], z ∈ S) ∧
      (p ++ [y,x]).Pairwise (fun v w => u v < u w) ∧ tripChain r (p ++ [y,x])
  let B := S.filter Endpoint
  let A := S \ B
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hAS : A ⊆ S := Finset.sdiff_subset
  have hAB : S.card = A.card + B.card := by
    rw [show A = S \ B from rfl, Finset.card_sdiff_of_subset hBS]
    exact (Nat.sub_add_cancel (Finset.card_le_card hBS)).symm
  refine ⟨A,B,hAS,hBS,hAB,?_,?_⟩
  · rintro ⟨l,hl,hmem,hsorted,hchain⟩
    obtain ⟨p,y,x,rfl⟩ := append_two_of_length l (by omega)
    have hxA := hmem x (by simp)
    exact (Finset.mem_sdiff.mp hxA).2 (Finset.mem_filter.mpr
      ⟨hAS hxA, p,y,hl,fun z hz => hAS (hmem z hz),hsorted,hchain⟩)
  · rintro ⟨l,hl,hmem,hsorted,hchain⟩
    cases l with
    | nil => simp at hl
    | cons x l =>
      cases l with
      | nil => simp at hl
      | cons y tail =>
        have hxB := hmem x (by simp)
        have hyB := hmem y (by simp)
        obtain ⟨p,z,hp,hpmem,hpsorted,hpcup⟩ := (Finset.mem_filter.mp hxB).2
        have hzS := hpmem z (by simp)
        have hxy : u x < u y := (List.pairwise_cons.mp hsorted).1 y (by simp)
        by_cases hpstep : r z x y
        · apply hplus
          refine ⟨p ++ [z,x,y],?_,?_,?_,trip_snoc r p z x y hpcup hpstep⟩
          · simp only [List.length_append, List.length_cons, List.length_nil] at hp ⊢
            omega
          · intro t ht
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with ht | rfl | rfl | rfl
            · exact hpmem t (List.mem_append_left _ ht)
            · exact hzS
            · exact hBS hxB
            · exact hBS hyB
          · have h := sorted_snoc u (p := p ++ [z]) (x := x) (y := y)
              (by simpa only [List.append_assoc, List.singleton_append] using hpsorted) hxy
            simpa only [List.append_assoc, List.singleton_append] using h
        · apply hminus
          refine ⟨z :: x :: y :: tail,?_,?_,List.pairwise_cons.mpr ⟨?_,hsorted⟩,?_⟩
          · simp only [List.length_cons] at hl ⊢
            omega
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hzS
            · exact hBS (hmem t ht)
          · have hzx : u z < u x := by simpa using (List.pairwise_append.mp hpsorted).2.1
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hzx
            · exact hzx.trans ((List.pairwise_cons.mp hsorted).1 _ ht)
          · exact ⟨hpstep,hchain⟩

/-- If neither orientation has a long chain, the binomial bound holds. -/
theorem card_le_choose (u : V → ℝ) (r : V → V → V → Prop)
    (a b : ℕ) (S : Finset V) (hU : Set.InjOn u (↑S : Set V))
    (hplus : ¬ HasChain u r S (a + 2))
    (hminus : ¬ HasChain u (fun x y z => ¬r x y z) S (b + 2)) :
    S.card ≤ (a + b).choose a := by
  have aux : ∀ k a b : ℕ, a+b = k → ∀ S : Finset V,
      Set.InjOn u (↑S : Set V) → ¬ HasChain u r S (a + 2) →
      ¬ HasChain u (fun x y z => ¬r x y z) S (b + 2) →
      S.card ≤ (a + b).choose a := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b hk S hU hplus hminus
      cases a with
      | zero =>
        simp only [Nat.choose_zero_right]
        exact Nat.le_of_not_gt (fun hc => hplus (has_two u r hU hc))
      | succ a =>
        cases b with
        | zero =>
          simp only [Nat.add_zero, Nat.choose_self]
          exact Nat.le_of_not_gt (fun hc => hminus (has_two u (fun x y z => ¬r x y z) hU hc))
        | succ b =>
          obtain ⟨A,B,hAS,hBS,hAB,hA,hB⟩ := endpoint_split u r a b S hplus hminus
          have hAc := ih (a + (b+1)) (by omega) a (b+1) rfl A
            (hU.mono hAS) hA (fun ⟨l,hl,hm,hs,hr⟩ => hminus ⟨l,hl,fun x hx => hAS (hm x hx),hs,hr⟩)
          have hBc := ih ((a+1) + b) (by omega) (a+1) b rfl B
            (hU.mono hBS) (fun ⟨l,hl,hm,hs,hr⟩ => hplus ⟨l,hl,fun x hx => hBS (hm x hx),hs,hr⟩) hB
          rw [hAB]
          have ha : a + (b + 1) = a + b + 1 := by omega
          have hb : a + 1 + b = a + b + 1 := by omega
          have hab : a.succ + b.succ = (a + b + 1).succ := by omega
          rw [ha] at hAc
          rw [hb] at hBc
          rw [hab, Nat.choose_succ_succ, Nat.succ_eq_add_one]
          omega
  exact aux _ a b rfl S hU hplus hminus

/-- The finite cups-caps theorem in adjacent-triple form. -/
theorem cups_or_caps (u : V → ℝ) (r : V → V → V → Prop) (a b : ℕ)
    (S : Finset V) (hU : Set.InjOn u (↑S : Set V)) (hS : (a + b).choose a < S.card) :
    HasChain u r S (a + 2) ∨ HasChain u (fun x y z => ¬r x y z) S (b + 2) := by
  classical
  by_cases h : HasChain u r S (a + 2)
  · exact Or.inl h
  · exact Or.inr (by_contra fun hn => (card_le_choose u r a b S hU h hn).not_gt hS)



end OMA.Erdos651CupsCaps

/- Slope coordinates and supporting lines for a line-free planar family. -/

namespace OMA.Erdos651Planar

def horizontal (p : Fin 2 → ℝ) := p 0 - p 1
def vertical (p : Fin 2 → ℝ) := p 0 + p 1

noncomputable def slope (p q : Fin 2 → ℝ) :=
  (vertical q - vertical p) / (horizontal q - horizontal p)

theorem horizontal_ne_of_line_free {p q : Fin 2 → ℝ} (hne : p ≠ q)
    (hfree : ¬ ∃ t : ℝ, ∀ k, (1 - t) * p k + t * q k ≤ 0) :
    horizontal p ≠ horizontal q := by
  intro hu
  have he : q 0 - p 0 = q 1 - p 1 := by unfold horizontal at hu; linarith
  have hd : q 0 - p 0 ≠ 0 := by
    intro hd
    apply hne
    funext k
    fin_cases k
    · change p 0 = q 0
      linarith
    · change p 1 = q 1
      linarith
  let t := -(max (p 0) (p 1)) / (q 0 - p 0)
  have hmul : t * (q 0 - p 0) = -(max (p 0) (p 1)) :=
    div_mul_cancel₀ _ hd
  apply hfree
  refine ⟨t, ?_⟩
  intro k
  have hk : q k - p k = q 0 - p 0 := by fin_cases k <;> simp_all
  have hp : p k ≤ max (p 0) (p 1) := by
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc
    (1 - t) * p k + t * q k = p k + t * (q k - p k) := by ring
    _ ≤ 0 := by rw [hk, hmul]; linarith

theorem slope_in_interval {p q : Fin 2 → ℝ} (h : horizontal p < horizontal q)
    (hfree : ¬ ∃ t : ℝ, ∀ k, (1 - t) * p k + t * q k ≤ 0) :
    -1 ≤ slope p q ∧ slope p q ≤ 1 := by
  have hA : 0 < horizontal q - horizontal p := sub_pos.mpr h
  have hu : p 0 - p 1 < q 0 - q 1 := h
  have same_direction (hd0 : q 0 - p 0 ≠ 0)
      (hd : 0 < (q 1 - p 1) / (q 0 - p 0)) : False := by
    let w := (q 1 - p 1) / (q 0 - p 0)
    let c := max (p 0) (p 1 / w)
    let t := -c / (q 0 - p 0)
    have ht : t * (q 0 - p 0) = -c := div_mul_cancel₀ _ hd0
    have he : t * (q 1 - p 1) = -c * w := by
      dsimp [t, w]
      ring
    have hc0 : p 0 ≤ c := le_max_left _ _
    have hc1 : p 1 ≤ c * w := (div_le_iff₀ hd).mp (le_max_right _ _)
    apply hfree
    refine ⟨t, ?_⟩
    intro k
    fin_cases k
    · change (1 - t) * p 0 + t * q 0 ≤ 0
      linarith only [ht, hc0]
    · change (1 - t) * p 1 + t * q 1 ≤ 0
      linarith only [he, hc1]
  have h0 : 0 ≤ q 0 - p 0 := by
    by_contra! h0
    have h1 : q 1 - p 1 < 0 := by linarith
    exact same_direction h0.ne (div_pos_of_neg_of_neg h1 h0)
  have h1 : q 1 - p 1 ≤ 0 := by
    by_contra! h1
    have h0 : 0 < q 0 - p 0 := by linarith
    exact same_direction h0.ne' (div_pos h1 h0)
  unfold slope
  constructor
  · apply (le_div_iff₀ hA).2
    unfold horizontal vertical
    linarith
  · apply (div_le_iff₀ hA).2
    unfold horizontal vertical
    linarith

theorem secant_positive {p q : Fin 2 → ℝ} (h : horizontal p ≠ horizontal q)
    (hfree : ¬ ∃ t : ℝ, ∀ k, (1 - t) * p k + t * q k ≤ 0) :
    0 < vertical p - slope p q * horizontal p := by
  by_contra! hnot
  have hd : horizontal q - horizontal p ≠ 0 := sub_ne_zero.mpr h.symm
  let t := -horizontal p / (horizontal q - horizontal p)
  have hu : (1 - t) * horizontal p + t * horizontal q = 0 := by
    have hh : t * (horizontal q - horizontal p) = -horizontal p := div_mul_cancel₀ _ hd
    linarith only [hh]
  have hv : (1 - t) * vertical p + t * vertical q ≤ 0 := by
    have he : t * (vertical q - vertical p) = -slope p q * horizontal p := by
      unfold slope t
      ring
    linarith only [he, hnot]
  unfold horizontal at hu
  unfold vertical at hv
  apply hfree
  refine ⟨t, ?_⟩
  intro k
  fin_cases k
  · change (1 - t) * p 0 + t * q 0 ≤ 0
    linarith only [hu, hv]
  · change (1 - t) * p 1 + t * q 1 ≤ 0
    linarith only [hu, hv]

theorem secant_nonpos_on_quadrant {p q : Fin 2 → ℝ} (h : horizontal p < horizontal q)
    (hfree : ¬ ∃ t : ℝ, ∀ k, (1 - t) * p k + t * q k ≤ 0)
    {z : Fin 2 → ℝ} (hz : ∀ k, z k ≤ 0) :
    vertical z - slope p q * horizontal z ≤ 0 := by
  obtain ⟨hs₁, hs₂⟩ := slope_in_interval h hfree
  have h0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - slope p q by linarith) (hz 0)
  have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + slope p q by linarith) (hz 1)
  unfold horizontal vertical
  linarith only [h0, h1]

theorem slope_symm (p q : Fin 2 → ℝ) : slope p q = slope q p := by
  unfold slope
  rw [← neg_sub (vertical p) (vertical q), ← neg_sub (horizontal p) (horizontal q),
    neg_div_neg_eq]

theorem slope_average {p q r : Fin 2 → ℝ}
    (hpq : horizontal p < horizontal q) (hqr : horizontal q < horizontal r) :
    (horizontal r - horizontal p) * slope p r =
      (horizontal q - horizontal p) * slope p q +
        (horizontal r - horizontal q) * slope q r := by
  unfold slope
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (hpq.trans hqr).ne'),
    mul_div_cancel₀ _ (sub_ne_zero.mpr hpq.ne'),
    mul_div_cancel₀ _ (sub_ne_zero.mpr hqr.ne')]
  ring

/-- A supporting level can meet a set in at most one point other than the
point being tested. This suffices to exclude the latter from the convex hull. -/
theorem support_excludes {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (S : Set E) (x y : E) (hxy : x ≠ y)
    (h : ∀ z ∈ S, L z ≤ L x ∧ (L z = L x → z = y)) :
    x ∉ convexHull ℝ S := by
  let C : Set E := {z | L z ≤ L x ∧ (L z = L x → z = y)}
  have hC : Convex ℝ C := by
    intro p hp q hq a b ha hb hab
    have hp' : L p ≤ L x ∧ (L p = L x → p = y) := hp
    have hq' : L q ≤ L x ∧ (L q = L x → q = y) := hq
    change L (a • p + b • q) ≤ L x ∧ (L (a • p + b • q) = L x → a • p + b • q = y)
    simp only [map_add, map_smul, smul_eq_mul]
    have hap := mul_le_mul_of_nonneg_left hp'.1 ha
    have hbq := mul_le_mul_of_nonneg_left hq'.1 hb
    have hlevel : a * L x + b * L x = L x := by rw [← add_mul, hab, one_mul]
    refine ⟨by linarith only [hap, hbq, hlevel], fun hs => ?_⟩
    rcases eq_or_lt_of_le ha with hale | hap'
    · have ha0 : a = 0 := hale.symm
      have hb1 : b = 1 := by linarith
      have hqy : q = y := hq'.2 (by simpa [ha0, hb1] using hs)
      simp [ha0, hb1, hqy]
    rcases eq_or_lt_of_le hb with hble | hbq'
    · have hb0 : b = 0 := hble.symm
      have ha1 : a = 1 := by linarith
      have hpy : p = y := hp'.2 (by simpa [ha1, hb0] using hs)
      simp [ha1, hb0, hpy]
    · have hlevels : L p = L x ∧ L q = L x := by
        constructor
        · apply le_antisymm hp'.1
          by_contra! hlt
          have hm := mul_lt_mul_of_pos_left hlt hap'
          linarith only [hm, hbq, hs, hlevel]
        · apply le_antisymm hq'.1
          by_contra! hlt
          have hm := mul_lt_mul_of_pos_left hlt hbq'
          linarith only [hap, hm, hs, hlevel]
      rw [hp'.2 hlevels.1, hq'.2 hlevels.2, ← add_smul, hab, one_smul]
  intro hx
  have hxC : x ∈ C := convexHull_min h hC hx
  exact hxy (hxC.2 rfl)

theorem secant_comparison {p q : Fin 2 → ℝ} (h : horizontal p < horizontal q)
    (ε l : ℝ) :
    (ε * vertical q - l * horizontal q ≤ ε * vertical p - l * horizontal p ↔
      ε * slope p q ≤ l) ∧
    (ε * vertical p - l * horizontal p ≤ ε * vertical q - l * horizontal q ↔
      l ≤ ε * slope p q) := by
  have he : (horizontal q - horizontal p) * slope p q = vertical q - vertical p :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')
  have eq : (horizontal q - horizontal p) * (ε * slope p q) =
      ε * (vertical q - vertical p) := by linear_combination ε * he
  have hp := sub_pos.mpr h
  constructor
  · constructor
    · intro hle
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [eq, hle]
    · intro hle
      have hm := mul_le_mul_of_nonneg_left hle hp.le
      nlinarith only [eq, hm]
  · constructor
    · intro hle
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [eq, hle]
    · intro hle
      have hm := mul_le_mul_of_nonneg_left hle hp.le
      nlinarith only [eq, hm]

noncomputable def slopeFunctional (ε l : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ε * vertical p - l * horizontal p
  map_add' p q := by simp [vertical, horizontal]; ring
  map_smul' a p := by simp [vertical, horizontal]; ring

/-- Given an everywhere decreasing signed slope, pick a secant whose line
supports every other point and meets the family in just its two endpoints. -/
theorem supporting_secant {V : Type*} [DecidableEq V] (K : Finset V)
    (f : V → Fin 2 → ℝ) (ε : ℝ) (hm : 1 < K.card)
    (hu : Set.InjOn (fun x => horizontal (f x)) (K : Set V))
    (hs : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
      horizontal (f x) < horizontal (f y) → horizontal (f y) < horizontal (f z) →
      ε * slope (f y) (f z) < ε * slope (f x) (f y))
    (x : V) (hx : x ∈ K) :
    ∃ y ∈ K, y ≠ x ∧
      ∀ z ∈ K.erase x,
        slopeFunctional ε (ε * slope (f x) (f y)) (f z) ≤
          slopeFunctional ε (ε * slope (f x) (f y)) (f x) ∧
        (slopeFunctional ε (ε * slope (f x) (f y)) (f z) =
          slopeFunctional ε (ε * slope (f x) (f y)) (f x) → z = y) := by
  let u (z : V) := horizontal (f z)
  let R := K.filter (fun z => u x < u z)
  let A := K.filter (fun z => u z < u x)
  let w (y z : V) := ε * slope (f y) (f z)
  have wcomm (y z : V) : w y z = w z y := by simp only [w, slope_symm (f y) (f z)]
  have hune (y : V) (hy : y ∈ K) (hne : y ≠ x) : u y ≠ u x :=
    fun h => hne (hu hy hx h)
  have slope_inj (y z : V) (hy : y ∈ K) (hz : z ∈ K)
      (hxy : u x ≠ u y) (hxz : u x ≠ u z) (he : w x y = w x z) : y = z := by
    by_contra hne
    have hyz : u y ≠ u z := fun h => hne (hu hy hz h)
    have avg {p q r : V} (hpq : u p < u q) (hqr : u q < u r) :
        (u r - u p) * w p r = (u q - u p) * w p q + (u r - u q) * w q r := by
      linear_combination ε * slope_average (p := f p) (q := f q) (r := f r) hpq hqr
    rcases lt_or_gt_of_ne hxy with hxyL | hxyR <;>
      rcases lt_or_gt_of_ne hxz with hxzL | hxzR
    · rcases lt_or_gt_of_ne hyz with hyzL | hyzR
      · have hh := avg hxyL hyzL
        have hlt := hs x hx y hy z hz hxyL hyzL
        rw [← he] at hh
        have hp := mul_lt_mul_of_pos_left hlt (sub_pos.mpr hyzL)
        nlinarith only [hh, hp]
      · have hh := avg hxzL hyzR
        have hlt := hs x hx z hz y hy hxzL hyzR
        rw [he] at hh
        have hp := mul_lt_mul_of_pos_left hlt (sub_pos.mpr hyzR)
        nlinarith only [hh, hp]
    · have hlt := hs z hz x hx y hy hxzR hxyL
      change w x y < w z x at hlt
      rw [wcomm z x, he] at hlt
      exact (lt_irrefl _ hlt)
    · have hlt := hs y hy x hx z hz hxyR hxzL
      change w x z < w y x at hlt
      rw [wcomm y x, he] at hlt
      exact (lt_irrefl _ hlt)
    · rcases lt_or_gt_of_ne hyz with hyzL | hyzR
      · have hh := avg hyzL hxzR
        have hlt : w z x < w y z := hs y hy z hz x hx hyzL hxzR
        rw [wcomm z x] at hlt
        rw [wcomm y x, wcomm z x, he] at hh
        have hp := mul_lt_mul_of_pos_left hlt (sub_pos.mpr hyzL)
        nlinarith only [hh, hp]
      · have hh := avg hyzR hxyR
        have hlt : w y x < w z y := hs z hz y hy x hx hyzR hxyR
        rw [wcomm y x, he] at hlt
        rw [wcomm z x, wcomm y x, he] at hh
        have hp := mul_lt_mul_of_pos_left hlt (sub_pos.mpr hyzR)
        nlinarith only [hh, hp]
  by_cases hR : R.Nonempty
  · obtain ⟨y, hyR, hymax⟩ := R.exists_max_image (w x) hR
    obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hyR
    refine ⟨y, hy, fun e => (lt_irrefl _ (e ▸ hxy)), fun z hz => ?_⟩
    obtain ⟨hzne, hzK⟩ := Finset.mem_erase.mp hz
    rcases lt_or_gt_of_ne (hune z hzK hzne) with hzx | hxz
    · have hs' : w x y < w z x := hs z hzK x hx y hy hzx hxy
      have hc := (secant_comparison (p := f z) (q := f x) hzx ε (w x y)).2
      refine ⟨hc.2 hs'.le, fun he => ?_⟩
      have hb := (secant_comparison (p := f z) (q := f x) hzx ε (w x y)).1
      exact ((not_le_of_gt hs') (hb.1 he.symm.le)).elim
    · have hs' := hymax z (Finset.mem_filter.mpr ⟨hzK, hxz⟩)
      have hc := secant_comparison (p := f x) (q := f z) hxz ε (w x y)
      exact ⟨hc.1.2 hs', fun he => slope_inj z y hzK hy hxz.ne hxy.ne
        (le_antisymm hs' (hc.2.1 he.symm.le))⟩
  · obtain ⟨y₀, hy₀, hne⟩ := Finset.exists_mem_ne hm x
    have hy₀A : y₀ ∈ A := by
      rcases lt_or_gt_of_ne (hune y₀ hy₀ hne) with hlt | hlt
      · exact Finset.mem_filter.mpr ⟨hy₀, hlt⟩
      · exact (hR ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hlt⟩⟩).elim
    obtain ⟨y, hyA, hymin⟩ := A.exists_min_image (fun z => w z x) ⟨_, hy₀A⟩
    obtain ⟨hy, hyx⟩ := Finset.mem_filter.mp hyA
    refine ⟨y, hy, fun e => (lt_irrefl _ (e ▸ hyx)), fun z hz => ?_⟩
    obtain ⟨hzne, hzK⟩ := Finset.mem_erase.mp hz
    rcases lt_or_gt_of_ne (hune z hzK hzne) with hzx | hxz
    · have hs' := hymin z (Finset.mem_filter.mpr ⟨hzK, hzx⟩)
      rw [wcomm y x] at hs'
      have hc := secant_comparison (p := f z) (q := f x) hzx ε (w x y)
      refine ⟨hc.2.2 hs', fun he => ?_⟩
      apply slope_inj z y hzK hy hzx.ne.symm hyx.ne.symm
      rw [wcomm x z]
      exact le_antisymm (hc.1.1 he.symm.le) hs'
    · exact (hR ⟨z, Finset.mem_filter.mpr ⟨hzK, hxz⟩⟩).elim

end OMA.Erdos651Planar

namespace OMA.Erdos651Planar

variable {V : Type} [DecidableEq V]

/-- General position for pairs gives injectivity on the given index set. -/
theorem injOn_of_general_position (S : Finset V) (f : V → Fin 2 → ℝ)
    (hgen : ∀ Z ⊆ S, Z.card ≤ 3 → AffineIndependent ℝ (fun z : ↥(Z : Set V) => f z)) :
    Set.InjOn f (↑S : Set V) := by
  intro p hp q hq he
  let Z : Finset V := {p,q}
  have hZ : Z ⊆ S := by
    intro z hz
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  have hZc : Z.card ≤ 3 :=
    (Finset.card_insert_le p {q}).trans (by simp)
  have h := (hgen Z hZ hZc).injective
  exact congrArg Subtype.val (h (a₁ := ⟨p,by simp [Z]⟩) (a₂ := ⟨q,by simp [Z]⟩) he)

/-- General position for triples rules out coincident slopes of successive secants. -/
theorem slope_ne_of_general_position (S : Finset V) (f : V → Fin 2 → ℝ)
    (hgen : ∀ Z ⊆ S, Z.card ≤ 3 → AffineIndependent ℝ (fun z : ↥(Z : Set V) => f z))
    {p q r : V} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hpq : horizontal (f p) < horizontal (f q))
    (hqr : horizontal (f q) < horizontal (f r)) :
    slope (f p) (f q) ≠ slope (f q) (f r) := by
  intro he
  let Z : Finset V := {p,q,r}
  have hZ : Z ⊆ S := by
    intro z hz
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  have hZc : Z.card ≤ 3 := by
    have hp' := Finset.card_insert_le p ({q,r} : Finset V)
    have hq' := Finset.card_insert_le q ({r} : Finset V)
    simp only [Finset.card_singleton] at hq'
    change ({p,q,r} : Finset V).card ≤ 3
    omega
  let P : ↥(Z : Set V) := ⟨p,by simp [Z]⟩
  let Q : ↥(Z : Set V) := ⟨q,by simp [Z]⟩
  let R : ↥(Z : Set V) := ⟨r,by simp [Z]⟩
  have hQP : Q ≠ P := fun h => hpq.ne' (congrArg (horizontal ∘ f ∘ Subtype.val) h)
  have hQR : Q ≠ R := fun h => hqr.ne (congrArg (horizontal ∘ f ∘ Subtype.val) h)
  let t := (horizontal (f q) - horizontal (f p)) / (horizontal (f r) - horizontal (f p))
  have hu : t * (horizontal (f r) - horizontal (f p)) = horizontal (f q) - horizontal (f p) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (hpq.trans hqr).ne')
  have hv₁ : (horizontal (f q) - horizontal (f p)) * slope (f p) (f q) =
      vertical (f q) - vertical (f p) := mul_div_cancel₀ _ (sub_ne_zero.mpr hpq.ne')
  have hv₂ : (horizontal (f r) - horizontal (f q)) * slope (f p) (f q) =
      vertical (f r) - vertical (f q) := by
    rw [he]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hqr.ne')
  have hv₃ : (horizontal (f r) - horizontal (f p)) * slope (f p) (f q) =
      vertical (f r) - vertical (f p) := by linear_combination hv₁ + hv₂
  have hv : t * (vertical (f r) - vertical (f p)) = vertical (f q) - vertical (f p) := by
    rw [← hv₃, ← mul_assoc, hu, hv₁]
  have hmid : f q = AffineMap.lineMap (f p) (f r) t := by
    rw [AffineMap.lineMap_apply_module]
    funext i
    unfold horizontal at hu
    unfold vertical at hv
    fin_cases i
    · change f q 0 = (1-t) * f p 0 + t * f r 0
      linarith only [hu,hv]
    · change f q 1 = (1-t) * f p 1 + t * f r 1
      linarith only [hu,hv]
  let g : ↥(Z : Set V) → (Fin 2 → ℝ) := fun z => f z
  have hgm : f q ∈ affineSpan ℝ (g '' ({P,R} : Set ↥(Z : Set V))) := by
    rw [hmid]
    apply AffineMap.lineMap_mem
    · exact subset_affineSpan ℝ _ ⟨P,by simp,rfl⟩
    · exact subset_affineSpan ℝ _ ⟨R,by simp,rfl⟩
  have hm := ((hgen Z hZ hZc).mem_affineSpan_iff Q {P,R}).mp hgm
  simp [hQP,hQR] at hm

end OMA.Erdos651Planar

/- Convert adjacent slope inequalities to inequalities for every ordered triple. -/

namespace OMA.Erdos651Planar

open OMA.Erdos651CupsCaps

variable {V : Type} (f : V → Fin 2 → ℝ) (ε : ℝ)

private theorem signed_between {p q r : V}
    (hpq : horizontal (f p) < horizontal (f q)) (hqr : horizontal (f q) < horizontal (f r))
    (h : ε * slope (f q) (f r) < ε * slope (f p) (f q)) :
    ε * slope (f q) (f r) < ε * slope (f p) (f r) ∧
      ε * slope (f p) (f r) < ε * slope (f p) (f q) := by
  have he : (horizontal (f r) - horizontal (f p)) * (ε * slope (f p) (f r)) =
      (horizontal (f q) - horizontal (f p)) * (ε * slope (f p) (f q)) +
        (horizontal (f r) - horizontal (f q)) * (ε * slope (f q) (f r)) := by
    linear_combination ε * slope_average hpq hqr
  have ha := mul_lt_mul_of_pos_left h (sub_pos.mpr hqr)
  have hb := mul_lt_mul_of_pos_left h (sub_pos.mpr hpq)
  constructor
  · by_contra! hbad
    have hc := mul_le_mul_of_nonneg_left hbad (sub_nonneg.mpr (hpq.trans hqr).le)
    nlinarith only [he, hb, hc]
  · by_contra! hbad
    have hc := mul_le_mul_of_nonneg_left hbad (sub_nonneg.mpr (hpq.trans hqr).le)
    nlinarith only [he, ha, hc]

private theorem score_next (L : List V) (x y : V)
    (hOrd : (x :: y :: L).Pairwise (fun p q => horizontal (f p) < horizontal (f q)))
    (hTrip : tripChain (fun p q r => ε * slope (f q) (f r) < ε * slope (f p) (f q))
      (x :: y :: L)) :
    ∀ z ∈ L, ε * slope (f y) (f z) < ε * slope (f x) (f y) := by
  induction L generalizing x y with
  | nil => simp
  | cons w L ih =>
    intro z hz
    have ht := List.pairwise_cons.mp hOrd
    have hu := List.pairwise_cons.mp ht.2
    have hw := List.pairwise_cons.mp hu.2
    have hyp := hTrip.1
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hyp
    · have hz' := ih y w ht.2 hTrip.2 z hz
      exact (signed_between f ε (hu.1 _ List.mem_cons_self) (hw.1 _ hz) hz').2.trans hyp

theorem all_triples_of_chain (L : List V)
    (hOrd : L.Pairwise (fun p q => horizontal (f p) < horizontal (f q)))
    (hTrip : tripChain (fun p q r => ε * slope (f q) (f r) < ε * slope (f p) (f q)) L) :
    ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      horizontal (f x) < horizontal (f y) → horizontal (f y) < horizontal (f z) →
      ε * slope (f y) (f z) < ε * slope (f x) (f y) := by
  induction L with
  | nil => simp
  | cons v L ih =>
    intro x hx y hy z hz hxy hyz
    have hord := List.pairwise_cons.mp hOrd
    have inner : tripChain (fun p q r => ε * slope (f q) (f r) < ε * slope (f p) (f q)) L := by
      rcases L with _ | ⟨p, _ | ⟨q, L⟩⟩
      · trivial
      · trivial
      · exact hTrip.2
    have hyL : y ∈ L := by
      rcases List.mem_cons.mp hy with rfl | hyL
      · rcases List.mem_cons.mp hx with rfl | hxL
        · exact (lt_irrefl _ hxy).elim
        · exact ((not_lt_of_gt (hord.1 _ hxL)) hxy).elim
      · exact hyL
    have hzL : z ∈ L := by
      rcases List.mem_cons.mp hz with rfl | hzL
      · exact ((not_lt_of_gt (hord.1 _ hyL)) hyz).elim
      · exact hzL
    rcases List.mem_cons.mp hx with rfl | hxL
    · rcases L with _ | ⟨w, L⟩
      · simp at hyL
      have hw := List.pairwise_cons.mp hord.2
      have hzTail : z ∈ L := by
        rcases List.mem_cons.mp hzL with rfl | hzT
        · rcases List.mem_cons.mp hyL with rfl | hyT
          · exact (lt_irrefl _ hyz).elim
          · exact ((not_lt_of_gt (hw.1 _ hyT)) hyz).elim
        · exact hzT
      rcases List.mem_cons.mp hyL with rfl | hyTail
      · exact score_next f ε L x y hOrd hTrip z hzTail
      · have hwy := hw.1 _ hyTail
        have hxw := hord.1 w List.mem_cons_self
        have hleft := score_next f ε L x w hOrd hTrip y hyTail
        have hright := ih hord.2 inner w List.mem_cons_self y hyL z hzL hwy hyz
        exact hright.trans (signed_between f ε hxw hwy hleft).1
    · exact ih hord.2 inner x hxL y hyL z hzL hxy hyz

end OMA.Erdos651Planar

/- Complete planar cups-versus-caps witness transport. -/

namespace OMA.Erdos651Planar

open OMA.Erdos651CupsCaps

variable {V : Type}

private theorem cup_to_signed (f : V → Fin 2 → ℝ) (S : Finset V)
    (hNe : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, horizontal (f x) < horizontal (f y) →
      horizontal (f y) < horizontal (f z) → slope (f y) (f z) ≠ slope (f x) (f y))
    (L : List V) (hm : ∀ x ∈ L, x ∈ S)
    (hord : L.Pairwise (fun x y => horizontal (f x) < horizontal (f y)))
    (h : tripChain (fun x y z => ¬(1 * slope (f y) (f z) < 1 * slope (f x) (f y))) L) :
    tripChain (fun x y z => (-1) * slope (f y) (f z) < (-1) * slope (f x) (f y)) L := by
  induction L with
  | nil => trivial
  | cons x L ih =>
    rcases L with _ | ⟨y, _ | ⟨z, L⟩⟩
    · trivial
    · trivial
    have hs := List.pairwise_cons.mp hord
    have hx := hm x List.mem_cons_self
    have hy := hm y (by simp)
    have hz := hm z (by simp)
    have hxy := hs.1 y List.mem_cons_self
    have hyz := (List.pairwise_cons.mp hs.2).1 z List.mem_cons_self
    have hNo := hNe x hx y hy z hz hxy hyz
    have hstep := (not_lt.mp (by simpa only [one_mul] using h.1 :
      ¬slope (f y) (f z) < slope (f x) (f y))).lt_of_ne hNo.symm
    change (-1 : ℝ) * slope (f y) (f z) < (-1) * slope (f x) (f y) ∧ _
    exact ⟨by linarith, ih (fun p hp => hm p (List.mem_cons_of_mem _ hp)) hs.2 h.2⟩

variable [DecidableEq V]

private theorem chain_finset (f : V → Fin 2 → ℝ) (S : Finset V) (ε : ℝ) (k : ℕ)
    (L : List V) (hl : L.length = k) (hlin : ∀ x ∈ L, x ∈ S)
    (hord : L.Pairwise (fun p q => horizontal (f p) < horizontal (f q)))
    (htrip : tripChain (fun p q r => ε * slope (f q) (f r) < ε * slope (f p) (f q)) L) :
    ∃ K ⊆ S, K.card = k ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K,
        horizontal (f p) < horizontal (f q) → horizontal (f q) < horizontal (f r) →
          ε * slope (f q) (f r) < ε * slope (f p) (f q) := by
  have hnd : L.Nodup := by
    change List.Pairwise (fun x y => x ≠ y) L
    apply hord.imp
    intro x y h he
    subst y
    exact (lt_irrefl _ h)
  refine ⟨L.toFinset, ?_, (List.toFinset_card_of_nodup hnd).trans hl, ?_⟩
  · intro x hx
    exact hlin x (List.mem_toFinset.mp hx)
  · intro p hp q hq r hr hpq hqr
    exact all_triples_of_chain f ε L hord htrip p (List.mem_toFinset.mp hp)
      q (List.mem_toFinset.mp hq) r (List.mem_toFinset.mp hr) hpq hqr

theorem planar_from_general_position_interfaces
    (hInjGP : ∀ (V : Type) [DecidableEq V] (S : Finset V) (f : V → Fin 2 → ℝ),
      (∀ Z ⊆ S, Z.card ≤ 3 → AffineIndependent ℝ (fun z : ↥(Z : Set V) => f z)) →
      Set.InjOn f (S : Set V))
    (hSlopeGP : ∀ (V : Type) [DecidableEq V] (S : Finset V) (f : V → Fin 2 → ℝ),
      (∀ Z ⊆ S, Z.card ≤ 3 → AffineIndependent ℝ (fun z : ↥(Z : Set V) => f z)) →
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, horizontal (f x) < horizontal (f y) →
        horizontal (f y) < horizontal (f z) → slope (f y) (f z) ≠ slope (f x) (f y)) :
    OMA.R_Erdos651_erdos_651_R1_H1_R1_H2_R1.H2 := by
  classical
  intro V inst S f a n hGen hFree ha hn hCard
  let u (x : V) := horizontal (f x)
  have hf := hInjGP V S f hGen
  have hu : Set.InjOn u (S : Set V) := by
    intro x hx y hy huEq
    by_contra hxy
    have hfNe := fun h => hxy (hf hx hy h)
    exact horizontal_ne_of_line_free hfNe (hFree x hx y hy hxy) huEq
  have hc : ((a - 2) + (n - 2)).choose (a - 2) < S.card := by
    rw [show a - 2 + (n - 2) = n + a - 4 by omega]
    omega
  obtain hCap | hCup := cups_or_caps u
    (fun x y z => (1 : ℝ) * slope (f y) (f z) < 1 * slope (f x) (f y))
    (a - 2) (n - 2) S hu hc
  · obtain ⟨L, hL, hLS, hOrd, hTrip⟩ := hCap
    obtain ⟨K, hKS, hK, hSlopes⟩ := chain_finset f S 1 a L (by omega) hLS hOrd hTrip
    right
    refine ⟨K, hKS, hK, fun x hx => ?_⟩
    have hsmall : 1 < K.card := by omega
    obtain ⟨y, hy, hxy, hsup⟩ := supporting_secant K f 1 hsmall (hu.mono hKS) hSlopes x hx
    let A := slopeFunctional 1 (1 * slope (f x) (f y))
    have huy : u x ≠ u y := fun h => hxy (hu (hKS hx) (hKS hy) h).symm
    have hval : 0 < A (f x) := by
      simpa [A, slopeFunctional] using secant_positive huy (hFree x (hKS hx) y (hKS hy) hxy.symm)
    apply support_excludes A _ _ (f y) (fun h => hxy (hf (hKS hx) (hKS hy) h).symm)
    intro q hq
    rcases hq with hquad | ⟨z, hz, rfl⟩
    · have hquad' : ∀ i : Fin 2, q i ≤ 0 := hquad
      have hneg : A q ≤ 0 := by
        rcases lt_or_gt_of_ne huy with hless | hgreater
        · simpa [A, slopeFunctional] using secant_nonpos_on_quadrant hless
            (hFree x (hKS hx) y (hKS hy) hxy.symm) hquad'
        · simpa [A, slopeFunctional, slope_symm (f x) (f y)] using secant_nonpos_on_quadrant hgreater
            (hFree y (hKS hy) x (hKS hx) hxy) hquad'
      exact ⟨hneg.trans hval.le, fun he => (not_le_of_gt hval (he ▸ hneg)).elim⟩
    · exact ⟨(hsup z hz).1, fun he => congrArg f ((hsup z hz).2 he)⟩
  · obtain ⟨L, hL, hLS, hOrd, hTrip⟩ := hCup
    have hSigned := cup_to_signed f S (hSlopeGP V S f hGen) L hLS hOrd hTrip
    obtain ⟨K, hKS, hK, hSlopes⟩ := chain_finset f S (-1) n L (by omega) hLS hOrd hSigned
    left
    refine ⟨K, hKS, hK, fun x hx => ?_⟩
    have hsmall : 1 < K.card := by omega
    obtain ⟨y, hy, hxy, hsup⟩ := supporting_secant K f (-1) hsmall (hu.mono hKS) hSlopes x hx
    let A := slopeFunctional (-1) ((-1) * slope (f x) (f y))
    apply support_excludes A _ _ (f y) (fun h => hxy (hf (hKS hx) (hKS hy) h).symm)
    rintro q ⟨z, hz, rfl⟩
    exact ⟨(hsup z hz).1, fun he => congrArg f ((hsup z hz).2 he)⟩

end OMA.Erdos651Planar

theorem OMA.solution : OMA.R_Erdos651_erdos_651_R1_H1_R1_H2_R1.H2 :=
  OMA.Erdos651Planar.planar_from_general_position_interfaces
    (fun _ _ S f hg => OMA.Erdos651Planar.injOn_of_general_position S f hg)
    (fun _ _ S f hg _ hx _ hy _ hz hxy hyz =>
      (OMA.Erdos651Planar.slope_ne_of_general_position S f hg hx hy hz hxy hyz).symm)
