import OMAReductions.R_erdos_576_R1

-- Step erdos-576.R1.H1: upper bound ex(n; Q3) <= C * n^(8/5) (Erdos and Simonovits, 1970)
-- Credit: @carterleffen

/-!
# Upper bound for `ex(n; Q3)`

We prove `OMA.R_erdos_576_R1.H1`, namely that there exists `C > 0` such that
`ex(n; Q3) ≤ C * n^(8/5)` for all sufficiently large `n` (in fact for all `n ≥ 1`, with `C = 220`).

The proof proceeds in three self-contained elementary steps:
1. **Asymmetric `C_6`-free bipartite bound**: Any bipartite graph `(X, Y)` without a 6-cycle
   satisfies `e(X, Y) ≤ 12 * |X|^(2/3) * |Y|^(2/3) + 24 * |X| + 16 * |Y|`.
   This is proved by passing to a bipartite core of large minimum degree on both sides via a
   maximizer argument, then analyzing the first two neighborhood layers from a root vertex
   using a 4-path-free edge bound (`e(U, W) ≤ 2|W| + |U|`).
2. **Reduction from `Q_3`-free to `C_6`-free neighborhood pairs**: Given a `Q_3`-free graph `G`
   on `n` vertices, take a maximum bipartite cut `(A, B)` (preserving at least half the edges)
   and pass to a bipartite core `(A', B')` of minimum degree at least `e' / (4n)`.
   For every `(u, w) ∈ A' × B'`, the induced bipartite graph between `N(w) \ {u}` and `N(u) \ {w}`
   is `C_6`-free, since a 6-cycle together with `u` and `w` forms a copy of `Q_3`.
3. **Double counting 3-edge paths**: Summing `e(N(w) \ {u}, N(u) \ {w})` over `(u, w) ∈ A' × B'`
   counts 3-edge paths in `(A', B')`, giving a lower bound of `(e'')^3 / (64 n^2)`, while summing
   the asymmetric `C_6` bound and applying elementary cubic AM-GM yields an upper bound of
   `12 * n^(2/3) * (e'')^(4/3) + 40 * n * e''`. Comparing the two bounds yields `e'' ≤ 82 * n^(8/5)`
   and hence `e(G) ≤ 220 * n^(8/5)`.
-/

namespace Erdos576H1

open Finset Filter
open scoped BigOperators

section BipartiteCore

open Classical

/-- Number of edges between finite sets `A` and `B` with respect to a relation `R`. -/
noncomputable def bipEdges {α β : Type*} (R : α → β → Prop) (A : Finset α) (B : Finset β) : ℕ :=
  ∑ x ∈ A, (B.filter (R x ·)).card

lemma bipEdges_comm {α β : Type*} (R : α → β → Prop) (A : Finset α) (B : Finset β) :
    bipEdges R A B = ∑ y ∈ B, (A.filter (R · y)).card := by
  simp only [bipEdges, Finset.card_filter]
  exact Finset.sum_comm

lemma bipEdges_empty_left {α β : Type*} (R : α → β → Prop) (B : Finset β) :
    bipEdges R ∅ B = 0 := by
  simp [bipEdges]

lemma bipEdges_empty_right {α β : Type*} (R : α → β → Prop) (A : Finset α) :
    bipEdges R A ∅ = 0 := by
  simp [bipEdges]

lemma bipEdges_erase_left {α β : Type*} [DecidableEq α] (R : α → β → Prop)
    (A : Finset α) (B : Finset β) {x : α} (hx : x ∈ A) :
    bipEdges R A B = (B.filter (R x ·)).card + bipEdges R (A.erase x) B := by
  unfold bipEdges
  exact (Finset.add_sum_erase A (fun a => (B.filter (R a ·)).card) hx).symm

lemma bipEdges_erase_right {α β : Type*} [DecidableEq β] (R : α → β → Prop)
    (A : Finset α) (B : Finset β) {y : β} (hy : y ∈ B) :
    bipEdges R A B = (A.filter (R · y)).card + bipEdges R A (B.erase y) := by
  rw [bipEdges_comm, bipEdges_comm]
  exact (Finset.add_sum_erase B (fun b => (A.filter (R · b)).card) hy).symm

lemma bipEdges_mono {α β : Type*} (R : α → β → Prop)
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    bipEdges R A₁ B₁ ≤ bipEdges R A₂ B₂ := by
  calc
    bipEdges R A₁ B₁ ≤ bipEdges R A₁ B₂ := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.card_le_card (Finset.filter_subset_filter _ hB)
    _ ≤ bipEdges R A₂ B₂ := Finset.sum_le_sum_of_subset hA

lemma bipEdges_union_left {α β : Type*} (R : α → β → Prop)
    {A₁ A₂ : Finset α} (hdisj : Disjoint A₁ A₂) (B : Finset β) :
    bipEdges R (A₁ ∪ A₂) B = bipEdges R A₁ B + bipEdges R A₂ B := by
  unfold bipEdges
  exact Finset.sum_union hdisj

lemma bipEdges_union_right {α β : Type*} (R : α → β → Prop)
    (A : Finset α) {B₁ B₂ : Finset β} (hdisj : Disjoint B₁ B₂) :
    bipEdges R A (B₁ ∪ B₂) = bipEdges R A B₁ + bipEdges R A B₂ := by
  rw [bipEdges_comm, bipEdges_comm, bipEdges_comm]
  exact Finset.sum_union hdisj

/-- General peeling lemma: a maximizer of `e(A, B) - a |A| - b |B|` yields a nonempty
bipartite core with minimum degree at least `a` on the left and `b` on the right. -/
lemma exists_bipartite_core {α β : Type*} (R : α → β → Prop)
    (X : Finset α) (Y : Finset β) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpos : 0 < (bipEdges R X Y : ℝ) - a * X.card - b * Y.card) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y,
      (bipEdges R X Y : ℝ) - a * X.card - b * Y.card ≤
        (bipEdges R X' Y' : ℝ) - a * X'.card - b * Y'.card ∧
      X'.Nonempty ∧ Y'.Nonempty ∧
      (∀ x ∈ X', a ≤ ((Y'.filter (R x ·)).card : ℝ)) ∧
      (∀ y ∈ Y', b ≤ ((X'.filter (R · y)).card : ℝ)) := by
  let S : Finset (Finset α × Finset β) := X.powerset ×ˢ Y.powerset
  let f : Finset α × Finset β → ℝ :=
    fun p => (bipEdges R p.1 p.2 : ℝ) - a * p.1.card - b * p.2.card
  have hXY : (X, Y) ∈ S := Finset.mem_product.2 ⟨Finset.mem_powerset.2 subset_rfl,
    Finset.mem_powerset.2 subset_rfl⟩
  obtain ⟨⟨X', Y'⟩, hmem, hmax⟩ := Finset.exists_max_image S f ⟨(X, Y), hXY⟩
  have hX' : X' ⊆ X := Finset.mem_powerset.1 (Finset.mem_product.1 hmem).1
  have hY' : Y' ⊆ Y := Finset.mem_powerset.1 (Finset.mem_product.1 hmem).2
  have hge : f (X, Y) ≤ f (X', Y') := hmax (X, Y) hXY
  have he_pos : (0 : ℝ) < (bipEdges R X' Y' : ℝ) := by
    have h1 : 0 < f (X', Y') := lt_of_lt_of_le hpos hge
    dsimp only [f] at h1
    have h2 : 0 ≤ a * (X'.card : ℝ) := mul_nonneg ha (Nat.cast_nonneg _)
    have h3 : 0 ≤ b * (Y'.card : ℝ) := mul_nonneg hb (Nat.cast_nonneg _)
    linarith
  have hX'_ne : X'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp [bipEdges_empty_left] at he_pos
  have hY'_ne : Y'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp [bipEdges_empty_right] at he_pos
  have hdegX : ∀ x ∈ X', a ≤ ((Y'.filter (R x ·)).card : ℝ) := by
    intro x hx
    have hmem_er : (X'.erase x, Y') ∈ S := Finset.mem_product.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset x X').trans hX'),
        Finset.mem_powerset.2 hY'⟩
    have hle := hmax (X'.erase x, Y') hmem_er
    dsimp only [f] at hle
    have hcard : ((X'.erase x).card : ℝ) = (X'.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.2 ⟨x, hx⟩), Nat.cast_one]
    have hed : (bipEdges R X' Y' : ℝ) =
        ((Y'.filter (R x ·)).card : ℝ) + (bipEdges R (X'.erase x) Y' : ℝ) := by
      exact_mod_cast bipEdges_erase_left R X' Y' hx
    rw [hcard, hed] at hle
    linarith
  have hdegY : ∀ y ∈ Y', b ≤ ((X'.filter (R · y)).card : ℝ) := by
    intro y hy
    have hmem_er : (X', Y'.erase y) ∈ S := Finset.mem_product.2
      ⟨Finset.mem_powerset.2 hX',
        Finset.mem_powerset.2 ((Finset.erase_subset y Y').trans hY')⟩
    have hle := hmax (X', Y'.erase y) hmem_er
    dsimp only [f] at hle
    have hcard : ((Y'.erase y).card : ℝ) = (Y'.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hy, Nat.cast_sub (Finset.card_pos.2 ⟨y, hy⟩), Nat.cast_one]
    have hed : (bipEdges R X' Y' : ℝ) =
        ((X'.filter (R · y)).card : ℝ) + (bipEdges R X' (Y'.erase y) : ℝ) := by
      exact_mod_cast bipEdges_erase_right R X' Y' hy
    rw [hcard, hed] at hle
    linarith
  exact ⟨X', hX', Y', hY', hge, hX'_ne, hY'_ne, hdegX, hdegY⟩

/-- Any bipartite graph `(U, W)` without a 4-edge path `u₁ - w₁ - u₂ - w₂ - u₃`
with distinct `u₁, u₂, u₃ ∈ U` and distinct `w₁, w₂ ∈ W` has at most `2|W| + |U|` edges. -/
lemma bipEdges_le_of_no_P4 {α β : Type*} (R : α → β → Prop)
    (U : Finset α) (W : Finset β)
    (hno : ¬ ∃ u₁ ∈ U, ∃ u₂ ∈ U, ∃ u₃ ∈ U, ∃ w₁ ∈ W, ∃ w₂ ∈ W,
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ w₁ ≠ w₂ ∧
      R u₁ w₁ ∧ R u₂ w₁ ∧ R u₂ w₂ ∧ R u₃ w₂) :
    bipEdges R U W ≤ 2 * W.card + U.card := by
  rw [bipEdges_comm]
  let Wle2 := W.filter (fun w => (U.filter (R · w)).card ≤ 2)
  let Wge3 := W.filter (fun w => ¬ (U.filter (R · w)).card ≤ 2)
  have hsplit : ∑ w ∈ W, (U.filter (R · w)).card =
      ∑ w ∈ Wle2, (U.filter (R · w)).card + ∑ w ∈ Wge3, (U.filter (R · w)).card := by
    exact (Finset.sum_filter_add_sum_filter_not W (fun w => (U.filter (R · w)).card ≤ 2)
      (fun w => (U.filter (R · w)).card)).symm
  rw [hsplit]
  have h1 : ∑ w ∈ Wle2, (U.filter (R · w)).card ≤ 2 * W.card := by
    calc
      ∑ w ∈ Wle2, (U.filter (R · w)).card ≤ ∑ _w ∈ Wle2, 2 := by
        apply Finset.sum_le_sum
        intro w hw
        exact (Finset.mem_filter.1 hw).2
      _ = 2 * Wle2.card := by simp [mul_comm]
      _ ≤ 2 * W.card := Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset _ _))
  have hdisj : (Wge3 : Set β).PairwiseDisjoint (fun w => U.filter (R · w)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u₂ hu₂_1 hu₂_2
    have hw₁' := Finset.mem_filter.1 hw₁
    have hw₂' := Finset.mem_filter.1 hw₂
    have hcard₁ : 3 ≤ (U.filter (R · w₁)).card := by omega
    have hcard₂ : 3 ≤ (U.filter (R · w₂)).card := by omega
    have hne_er₂ : ((U.filter (R · w₂)).erase u₂).Nonempty := by
      apply Finset.card_pos.1
      rw [Finset.card_erase_of_mem hu₂_2]
      omega
    obtain ⟨u₃, hu₃⟩ := hne_er₂
    have hu₃_ne : u₃ ≠ u₂ := (Finset.mem_erase.1 hu₃).1
    have hu₃_in : u₃ ∈ U.filter (R · w₂) := (Finset.mem_erase.1 hu₃).2
    have hne_er₁ : (((U.filter (R · w₁)).erase u₂).erase u₃).Nonempty := by
      apply Finset.card_pos.1
      have hsub1 : ((U.filter (R · w₁)).erase u₂).card ≥ 2 := by
        rw [Finset.card_erase_of_mem hu₂_1]
        omega
      have hsub2 : (((U.filter (R · w₁)).erase u₂).erase u₃).card ≥
          ((U.filter (R · w₁)).erase u₂).card - 1 := Finset.pred_card_le_card_erase
      omega
    obtain ⟨u₁, hu₁⟩ := hne_er₁
    have hu₁_ne3 : u₁ ≠ u₃ := (Finset.mem_erase.1 hu₁).1
    have hu₁_er2 := Finset.mem_erase.1 (Finset.mem_erase.1 hu₁).2
    have hu₁_ne2 : u₁ ≠ u₂ := hu₁_er2.1
    have hu₁_in : u₁ ∈ U.filter (R · w₁) := hu₁_er2.2
    exact hno ⟨u₁, (Finset.mem_filter.1 hu₁_in).1,
      u₂, (Finset.mem_filter.1 hu₂_1).1,
      u₃, (Finset.mem_filter.1 hu₃_in).1,
      w₁, hw₁'.1, w₂, hw₂'.1,
      hu₁_ne2, hu₁_ne3, hu₃_ne.symm, hne,
      (Finset.mem_filter.1 hu₁_in).2, (Finset.mem_filter.1 hu₂_1).2,
      (Finset.mem_filter.1 hu₂_2).2, (Finset.mem_filter.1 hu₃_in).2⟩
  have h2 : ∑ w ∈ Wge3, (U.filter (R · w)).card ≤ U.card := by
    rw [← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro u hu
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.1 hu
    exact (Finset.mem_filter.1 hw).1
  omega

/-- Presence of a 6-cycle in the bipartite graph `(X, Y)` with relation `R`. -/
def HasC6 {α β : Type*} (R : α → β → Prop) (X : Finset α) (Y : Finset β) : Prop :=
  ∃ x₁ ∈ X, ∃ x₂ ∈ X, ∃ x₃ ∈ X, ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y,
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
    R x₁ y₁ ∧ R x₂ y₁ ∧ R x₂ y₂ ∧ R x₃ y₂ ∧ R x₃ y₃ ∧ R x₁ y₃

lemma not_hasC6_mono {α β : Type*} {R : α → β → Prop}
    {X₁ X₂ : Finset α} {Y₁ Y₂ : Finset β} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂)
    (hfree : ¬ HasC6 R X₂ Y₂) : ¬ HasC6 R X₁ Y₁ := by
  intro ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, y₁, hy₁, y₂, hy₂, y₃, hy₃, rest⟩
  exact hfree ⟨x₁, hX hx₁, x₂, hX hx₂, x₃, hX hx₃, y₁, hY hy₁, y₂, hY hy₂, y₃, hY hy₃, rest⟩

/-- Pure real-algebra finish for the asymmetric `C_6` bound. -/
lemma real_c6_algebra {e s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hbound : (e / (4 * s)) ^ 2 * (e / (4 * t)) ≤ 24 * t) :
    e ≤ 12 * s ^ ((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) + 24 * s + 16 * t := by
  have he3 : e ^ 3 ≤ 1536 * s ^ 2 * t ^ 2 := by
    have hrew : (e / (4 * s)) ^ 2 * (e / (4 * t)) = e ^ 3 / (64 * s ^ 2 * t) := by
      field_simp
      ring
    rw [hrew, div_le_iff₀ (by positivity)] at hbound
    linarith
  have he_le : e ≤ 12 * s ^ ((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity)
    have hs3 : (s ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = s ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    have ht3 : (t ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = t ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    calc
      e ^ 3 ≤ 1536 * s ^ 2 * t ^ 2 := he3
      _ ≤ 1728 * s ^ 2 * t ^ 2 := by
        have : 0 ≤ s ^ 2 * t ^ 2 := by positivity
        linarith
      _ = (12 * s ^ ((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [mul_pow, mul_pow, hs3, ht3]; ring
  linarith

/-- Asymmetric Turan bound for `C_6`-free bipartite graphs. -/
lemma c6_free_bipEdges_bound {α β : Type*} (R : α → β → Prop)
    (X : Finset α) (Y : Finset β) (hfree : ¬ HasC6 R X Y) :
    (bipEdges R X Y : ℝ) ≤
      12 * (X.card : ℝ) ^ ((2 : ℝ) / 3) * (Y.card : ℝ) ^ ((2 : ℝ) / 3) +
      24 * (X.card : ℝ) + 16 * (Y.card : ℝ) := by
  have hnonneg_rpow : 0 ≤ 12 * (X.card : ℝ) ^ ((2 : ℝ) / 3) * (Y.card : ℝ) ^ ((2 : ℝ) / 3) := by
    positivity
  by_cases hXsmall : bipEdges R X Y ≤ 24 * X.card
  · have hcast : (bipEdges R X Y : ℝ) ≤ 24 * (X.card : ℝ) := by exact_mod_cast hXsmall
    have hYnonneg : (0 : ℝ) ≤ 16 * (Y.card : ℝ) := by positivity
    linarith
  by_cases hYsmall : bipEdges R X Y ≤ 16 * Y.card
  · have hcast : (bipEdges R X Y : ℝ) ≤ 16 * (Y.card : ℝ) := by exact_mod_cast hYsmall
    have hXnonneg : (0 : ℝ) ≤ 24 * (X.card : ℝ) := by positivity
    linarith
  have hXgt : 24 * X.card < bipEdges R X Y := Nat.lt_of_not_ge hXsmall
  have hYgt : 16 * Y.card < bipEdges R X Y := Nat.lt_of_not_ge hYsmall
  have he_pos : 0 < bipEdges R X Y := by omega
  have hX_pos : 0 < X.card := by
    by_contra h
    have h0 : X = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h0
    simp [bipEdges_empty_left] at he_pos
  have hY_pos : 0 < Y.card := by
    by_contra h
    have h0 : Y = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h0
    simp [bipEdges_empty_right] at he_pos
  set e : ℝ := (bipEdges R X Y : ℝ)
  set s : ℝ := (X.card : ℝ)
  set t : ℝ := (Y.card : ℝ)
  have hs_pos : 0 < s := by dsimp only [s]; exact_mod_cast hX_pos
  have ht_pos : 0 < t := by dsimp only [t]; exact_mod_cast hY_pos
  have he_gt_s : 24 * s < e := by dsimp only [e, s]; exact_mod_cast hXgt
  have he_gt_t : 16 * t < e := by dsimp only [e, t]; exact_mod_cast hYgt
  set a : ℝ := e / (4 * s)
  set b : ℝ := e / (4 * t)
  have ha6 : 6 < a := by
    dsimp only [a]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hb4 : 4 < b := by
    dsimp only [b]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hcore_pos : 0 < e - a * s - b * t := by
    have has : a * s = e / 4 := by dsimp only [a]; field_simp
    have hbt : b * t = e / 4 := by dsimp only [b]; field_simp
    linarith
  obtain ⟨X', hX'sub, Y', hY'sub, _, ⟨x₀, hx₀⟩, _, hdegX, hdegY⟩ :=
    exists_bipartite_core R X Y (by linarith) (by linarith) hcore_pos
  have hfree' : ¬ HasC6 R X' Y' := not_hasC6_mono hX'sub hY'sub hfree
  -- Layer 1 and Layer 2 from x₀
  let N₁ : Finset β := Y'.filter (R x₀ ·)
  let N₂ : Finset α := (X'.erase x₀).filter (fun x => (N₁.filter (R x ·)).Nonempty)
  let Y₂ : Finset β := Y' \ N₁
  let N₂_ge2 : Finset α := N₂.filter (fun x => 2 ≤ (N₁.filter (R x ·)).card)
  let N₂_eq1 : Finset α := N₂.filter (fun x => (N₁.filter (R x ·)).card = 1)
  -- Step (a): bipEdges R N₂ N₁ ≤ 2 * N₂.card + N₁.card
  have hlayer12 : bipEdges R N₂ N₁ ≤ 2 * N₂.card + N₁.card := by
    have hsw : bipEdges R N₂ N₁ = bipEdges (fun y x => R x y) N₁ N₂ := by
      rw [bipEdges_comm]; rfl
    rw [hsw]
    apply bipEdges_le_of_no_P4 (fun y x => R x y) N₁ N₂
    rintro ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, x₁, hx₁, x₂, hx₂,
      hy12, hy13, hy23, hx12, h1, h2, h3, h4⟩
    have hx₁_er := Finset.mem_erase.1 (Finset.mem_filter.1 hx₁).1
    have hx₂_er := Finset.mem_erase.1 (Finset.mem_filter.1 hx₂).1
    have hy₁' := Finset.mem_filter.1 hy₁
    have hy₂' := Finset.mem_filter.1 hy₂
    have hy₃' := Finset.mem_filter.1 hy₃
    exact hfree' ⟨x₀, hx₀, x₁, hx₁_er.2, x₂, hx₂_er.2,
      y₁, hy₁'.1, y₂, hy₂'.1, y₃, hy₃'.1,
      hx₁_er.1.symm, hx₂_er.1.symm, hx12,
      hy12, hy13, hy23,
      hy₁'.2, h1, h2, h3, h4, hy₃'.2⟩
  -- Step (b): exact degree sum for bipEdges R N₂ N₁
  have hlayer12_eq : bipEdges R N₂ N₁ = ∑ y ∈ N₁, ((X'.filter (R · y)).card - 1) := by
    rw [bipEdges_comm]
    apply Finset.sum_congr rfl
    intro y hy
    have hy' := Finset.mem_filter.1 hy
    have hfilt : N₂.filter (R · y) = (X'.filter (R · y)).erase x₀ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, N₂]
      constructor
      · rintro ⟨⟨⟨hne, hxX'⟩, _⟩, hRxy⟩
        exact ⟨hne, hxX', hRxy⟩
      · rintro ⟨hne, hxX', hRxy⟩
        exact ⟨⟨⟨hne, hxX'⟩, ⟨y, Finset.mem_filter.2 ⟨hy, hRxy⟩⟩⟩, hRxy⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hx₀, hy'.2⟩)]
  -- Step (c): bipEdges R N₂_ge2 Y₂ ≤ Y₂.card
  have hge2_bound : bipEdges R N₂_ge2 Y₂ ≤ Y₂.card := by
    rw [bipEdges_comm]
    calc
      ∑ y ∈ Y₂, (N₂_ge2.filter (R · y)).card ≤ ∑ _y ∈ Y₂, 1 := by
        apply Finset.sum_le_sum
        intro y hy
        have hy_sdiff := Finset.mem_sdiff.1 hy
        apply Finset.card_le_one.2
        intro x₁ hx₁ x₂ hx₂
        by_contra hne
        have hx₁_f := Finset.mem_filter.1 hx₁
        have hx₂_f := Finset.mem_filter.1 hx₂
        have hx₁_ge := Finset.mem_filter.1 hx₁_f.1
        have hx₂_ge := Finset.mem_filter.1 hx₂_f.1
        have hx₁_n2 := Finset.mem_filter.1 hx₁_ge.1
        have hx₂_n2 := Finset.mem_filter.1 hx₂_ge.1
        obtain ⟨y₂, hy₂⟩ := hx₂_n2.2
        have hy₁_ne : ((N₁.filter (R x₁ ·)).erase y₂).Nonempty := by
          apply Finset.card_pos.1
          have hpred := Finset.pred_card_le_card_erase (s := N₁.filter (R x₁ ·)) (a := y₂)
          omega
        obtain ⟨y₁, hy₁⟩ := hy₁_ne
        have hy₁_er := Finset.mem_erase.1 hy₁
        have hy₁_f := Finset.mem_filter.1 hy₁_er.2
        have hy₂_f := Finset.mem_filter.1 hy₂
        have hx₁_er := Finset.mem_erase.1 hx₁_n2.1
        have hx₂_er := Finset.mem_erase.1 hx₂_n2.1
        have hy₁_n1 := Finset.mem_filter.1 hy₁_f.1
        have hy₂_n1 := Finset.mem_filter.1 hy₂_f.1
        have hy_ne1 : y₁ ≠ y := fun heq => hy_sdiff.2 (heq ▸ hy₁_f.1)
        have hy_ne2 : y ≠ y₂ := fun heq => hy_sdiff.2 (heq.symm ▸ hy₂_f.1)
        exact hfree' ⟨x₀, hx₀, x₁, hx₁_er.2, x₂, hx₂_er.2,
          y₁, hy₁_n1.1, y, hy_sdiff.1, y₂, hy₂_n1.1,
          hx₁_er.1.symm, hx₂_er.1.symm, hne,
          hy_ne1, hy₁_er.1, hy_ne2,
          hy₁_n1.2, hy₁_f.2, hx₁_f.2, hx₂_f.2, hy₂_f.2, hy₂_n1.2⟩
      _ = Y₂.card := by simp
  -- Step (d): bipEdges R N₂_eq1 Y₂ ≤ 2 * Y₂.card + N₂_eq1.card
  have heq1_bound : bipEdges R N₂_eq1 Y₂ ≤ 2 * Y₂.card + N₂_eq1.card := by
    let A : β → Finset α := fun y₀ => N₂_eq1.filter (fun x => R x y₀)
    let B : β → Finset β := fun y₀ => Y₂.filter (fun y => ∃ x ∈ A y₀, R x y)
    have hA_disj : (N₁ : Set β).PairwiseDisjoint A := by
      intro y₁ hy₁ y₂ hy₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx₁' := Finset.mem_filter.1 hx₁
      have hx₂' := Finset.mem_filter.1 hx₂
      have hcard1 : (N₁.filter (R x ·)).card = 1 := (Finset.mem_filter.1 hx₁'.1).2
      obtain ⟨y', hy'⟩ := Finset.card_eq_one.1 hcard1
      have h1 : y₁ = y' := Finset.mem_singleton.1 (hy' ▸ Finset.mem_filter.2 ⟨hy₁, hx₁'.2⟩)
      have h2 : y₂ = y' := Finset.mem_singleton.1 (hy' ▸ Finset.mem_filter.2 ⟨hy₂, hx₂'.2⟩)
      exact hne (h1.trans h2.symm)
    have hA_union : N₁.biUnion A = N₂_eq1 := by
      ext x
      simp only [Finset.mem_biUnion, A, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · intro hx
        have hcard1 : (N₁.filter (R x ·)).card = 1 := (Finset.mem_filter.1 hx).2
        obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.1 hcard1
        have hy₀_mem : y₀ ∈ N₁.filter (R x ·) := hy₀ ▸ Finset.mem_singleton_self y₀
        have hy₀' := Finset.mem_filter.1 hy₀_mem
        exact ⟨y₀, hy₀'.1, hx, hy₀'.2⟩
    have hA_card : ∑ y₀ ∈ N₁, (A y₀).card = N₂_eq1.card := by
      rw [← Finset.card_biUnion hA_disj, hA_union]
    have hB_disj : (N₁ : Set β).PairwiseDisjoint B := by
      intro y₁ hy₁ y₂ hy₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁B hy₂B
      have hy₁B' := Finset.mem_filter.1 hy₁B
      have hy₂B' := Finset.mem_filter.1 hy₂B
      obtain ⟨x₁, hx₁A, hRx₁y⟩ := hy₁B'.2
      obtain ⟨x₂, hx₂A, hRx₂y⟩ := hy₂B'.2
      have hx₁_ne_x₂ : x₁ ≠ x₂ := fun heq =>
        Finset.disjoint_left.1 (hA_disj hy₁ hy₂ hne) hx₁A (heq ▸ hx₂A)
      have hx₁_f := Finset.mem_filter.1 hx₁A
      have hx₂_f := Finset.mem_filter.1 hx₂A
      have hx₁_er := Finset.mem_erase.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx₁_f.1).1).1
      have hx₂_er := Finset.mem_erase.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx₂_f.1).1).1
      have hy_sdiff := Finset.mem_sdiff.1 hy₁B'.1
      have hy₁_n1 := Finset.mem_filter.1 hy₁
      have hy₂_n1 := Finset.mem_filter.1 hy₂
      have hy_ne1 : y₁ ≠ y := fun heq => hy_sdiff.2 (heq ▸ hy₁)
      have hy_ne2 : y ≠ y₂ := fun heq => hy_sdiff.2 (heq.symm ▸ hy₂)
      exact hfree' ⟨x₀, hx₀, x₁, hx₁_er.2, x₂, hx₂_er.2,
        y₁, hy₁_n1.1, y, hy_sdiff.1, y₂, hy₂_n1.1,
        hx₁_er.1.symm, hx₂_er.1.symm, hx₁_ne_x₂,
        hy_ne1, hne, hy_ne2,
        hy₁_n1.2, hx₁_f.2, hRx₁y, hRx₂y, hx₂_f.2, hy₂_n1.2⟩
    have hB_card : ∑ y₀ ∈ N₁, (B y₀).card ≤ Y₂.card := by
      rw [← Finset.card_biUnion hB_disj]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨y₀, _, hyB⟩ := Finset.mem_biUnion.1 hy
      exact (Finset.mem_filter.1 hyB).1
    have hpiece : ∀ y₀ ∈ N₁, bipEdges R (A y₀) (B y₀) ≤ 2 * (B y₀).card + (A y₀).card := by
      intro y₀ hy₀
      apply bipEdges_le_of_no_P4 R (A y₀) (B y₀)
      rintro ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, y₁, hy₁, y₂, hy₂,
        hx12, hx13, hx23, hy12, h1, h2, h3, h4⟩
      have hx₁_f := Finset.mem_filter.1 hx₁
      have hx₂_f := Finset.mem_filter.1 hx₂
      have hx₃_f := Finset.mem_filter.1 hx₃
      have hx₁_X' := (Finset.mem_erase.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx₁_f.1).1).1).2
      have hx₂_X' := (Finset.mem_erase.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx₂_f.1).1).1).2
      have hx₃_X' := (Finset.mem_erase.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx₃_f.1).1).1).2
      have hy₁_s := Finset.mem_sdiff.1 (Finset.mem_filter.1 hy₁).1
      have hy₂_s := Finset.mem_sdiff.1 (Finset.mem_filter.1 hy₂).1
      have hy₀_Y' := (Finset.mem_filter.1 hy₀).1
      have hy10 : y₁ ≠ y₀ := fun heq => hy₁_s.2 (heq ▸ hy₀)
      have hy20 : y₂ ≠ y₀ := fun heq => hy₂_s.2 (heq ▸ hy₀)
      exact hfree' ⟨x₁, hx₁_X', x₂, hx₂_X', x₃, hx₃_X',
        y₁, hy₁_s.1, y₂, hy₂_s.1, y₀, hy₀_Y',
        hx12, hx13, hx23, hy12, hy10, hy20,
        h1, h2, h3, h4, hx₃_f.2, hx₁_f.2⟩
    have hsplit_eq1 : bipEdges R N₂_eq1 Y₂ = ∑ y₀ ∈ N₁, bipEdges R (A y₀) (B y₀) := by
      unfold bipEdges
      rw [← hA_union, Finset.sum_biUnion hA_disj]
      apply Finset.sum_congr rfl
      intro y₀ _
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      ext y
      simp only [Finset.mem_filter, B]
      constructor
      · rintro ⟨hyY₂, hRxy⟩; exact ⟨⟨hyY₂, ⟨x, hx, hRxy⟩⟩, hRxy⟩
      · rintro ⟨⟨hyY₂, _⟩, hRxy⟩; exact ⟨hyY₂, hRxy⟩
    rw [hsplit_eq1]
    calc
      ∑ y₀ ∈ N₁, bipEdges R (A y₀) (B y₀) ≤ ∑ y₀ ∈ N₁, (2 * (B y₀).card + (A y₀).card) :=
        Finset.sum_le_sum hpiece
      _ = 2 * (∑ y₀ ∈ N₁, (B y₀).card) + ∑ y₀ ∈ N₁, (A y₀).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * Y₂.card + N₂_eq1.card := by omega
  -- Step (e): combine all edges incident to N₂
  have hY'_split : Y' = N₁ ∪ Y₂ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Y₂, N₁, Finset.mem_filter]
    tauto
  have hY'_disj : Disjoint N₁ Y₂ := Finset.disjoint_sdiff
  have hN₂_split : N₂ = N₂_ge2 ∪ N₂_eq1 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, N₂_ge2, N₂_eq1]
    constructor
    · intro hx
      have hpos1 : 1 ≤ (N₁.filter (R x ·)).card :=
        Finset.card_pos.2 (Finset.mem_filter.1 hx).2
      by_cases h2 : 2 ≤ (N₁.filter (R x ·)).card
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hN₂_disj : Disjoint N₂_ge2 N₂_eq1 := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Finset.mem_filter.1 hx₁).2
    have h2 := (Finset.mem_filter.1 hx₂).2
    omega
  have hN₂_edges_ub : bipEdges R N₂ Y' ≤ 3 * N₂.card + 3 * Y'.card := by
    have h1 : bipEdges R N₂ Y' = bipEdges R N₂ N₁ + bipEdges R N₂ Y₂ := by
      conv_lhs => rw [hY'_split]
      exact bipEdges_union_right R N₂ hY'_disj
    have h2 : bipEdges R N₂ Y₂ = bipEdges R N₂_ge2 Y₂ + bipEdges R N₂_eq1 Y₂ := by
      conv_lhs => rw [hN₂_split]
      exact bipEdges_union_left R hN₂_disj Y₂
    have h3 : N₁.card + Y₂.card = Y'.card := by
      rw [← Finset.card_union_of_disjoint hY'_disj, ← hY'_split]
    have h4 : N₂_eq1.card ≤ N₂.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- Step (f): Real inequalities combining lower and upper bounds
  have hN₁_lb : a ≤ (N₁.card : ℝ) := hdegX x₀ hx₀
  have hN₂_lb : (b - 2) * (N₁.card : ℝ) ≤ 2 * (N₂.card : ℝ) := by
    have hsum_lb : (b - 1) * (N₁.card : ℝ) ≤ (bipEdges R N₂ N₁ : ℝ) := by
      rw [hlayer12_eq, Nat.cast_sum]
      calc
        (b - 1) * (N₁.card : ℝ) = ∑ _y ∈ N₁, (b - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ N₁, (((X'.filter (R · y)).card - 1 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro y hy
          have hy' := Finset.mem_filter.1 hy
          have hge1 : 1 ≤ (X'.filter (R · y)).card :=
            Finset.card_pos.2 ⟨x₀, Finset.mem_filter.2 ⟨hx₀, hy'.2⟩⟩
          rw [Nat.cast_sub hge1, Nat.cast_one]
          linarith [hdegY y hy'.1]
    have hlayer12_r : (bipEdges R N₂ N₁ : ℝ) ≤ 2 * (N₂.card : ℝ) + (N₁.card : ℝ) := by
      exact_mod_cast hlayer12
    linarith
  have hN₂_ub : (a - 3) * (N₂.card : ℝ) ≤ 3 * t := by
    have hsum_lb : a * (N₂.card : ℝ) ≤ (bipEdges R N₂ Y' : ℝ) := by
      unfold bipEdges
      rw [Nat.cast_sum]
      calc
        a * (N₂.card : ℝ) = ∑ _x ∈ N₂, a := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ N₂, ((Y'.filter (R x ·)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          exact hdegX x (Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).2
    have hub_r : (bipEdges R N₂ Y' : ℝ) ≤ 3 * (N₂.card : ℝ) + 3 * (Y'.card : ℝ) := by
      exact_mod_cast hN₂_edges_ub
    have hY'_le : (Y'.card : ℝ) ≤ t := by dsimp only [t]; exact_mod_cast Finset.card_le_card hY'sub
    linarith
  have hab_le : a * b ≤ 4 * (N₂.card : ℝ) := by
    have h1 : (b / 2) * a ≤ (b - 2) * (N₁.card : ℝ) := by nlinarith
    linarith
  have haN₂_le : a * (N₂.card : ℝ) ≤ 6 * t := by
    have hN₂_nn : (0 : ℝ) ≤ (N₂.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have ha2b : a ^ 2 * b ≤ 24 * t := by
    have ha_nn : 0 ≤ a := by linarith
    calc
      a ^ 2 * b = a * (a * b) := by ring
      _ ≤ a * (4 * (N₂.card : ℝ)) := mul_le_mul_of_nonneg_left hab_le ha_nn
      _ = 4 * (a * (N₂.card : ℝ)) := by ring
      _ ≤ 4 * (6 * t) := by linarith
      _ = 24 * t := by ring
  exact real_c6_algebra hs_pos ht_pos ha2b

end BipartiteCore

section HolderAndCut

open Classical

/-- Elementary Holder inequality for exponent `2/3`, proved via cubic AM-GM. -/
lemma sum_rpow_two_thirds_le {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, (f i) ^ ((2 : ℝ) / 3) ≤
      (S.card : ℝ) ^ ((1 : ℝ) / 3) * (∑ i ∈ S, f i) ^ ((2 : ℝ) / 3) := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.1 hS]
    simp
  set T : ℝ := ∑ i ∈ S, f i
  have hT_nn : 0 ≤ T := Finset.sum_nonneg hf
  by_cases hT0 : T = 0
  · have hzero : ∀ i ∈ S, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).1 hT0
    have hlhs : ∑ i ∈ S, (f i) ^ ((2 : ℝ) / 3) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hzero i hi]
      norm_num
    rw [hlhs, hT0]
    norm_num
  have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
  set lam : ℝ := T / (S.card : ℝ)
  have hlam_pos : 0 < lam := div_pos hT_pos hcard_pos
  have hpoint : ∀ i ∈ S,
      (f i) ^ ((2 : ℝ) / 3) ≤
        (2 / 3) * (lam ^ ((2 : ℝ) / 3) / lam) * f i + (1 / 3) * lam ^ ((2 : ℝ) / 3) := by
    intro i hi
    have hfi : 0 ≤ f i := hf i hi
    set u : ℝ := (f i / lam) ^ ((1 : ℝ) / 3)
    have hu_nn : 0 ≤ u := by positivity
    have hu3 : u ^ 3 = f i / lam := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hfi hlam_pos.le)]
      norm_num
    have hu2 : u ^ 2 = (f i) ^ ((2 : ℝ) / 3) / lam ^ ((2 : ℝ) / 3) := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hfi hlam_pos.le)]
      norm_num
      exact Real.div_rpow hfi hlam_pos.le ((2 : ℝ) / 3)
    have hamgm : 3 * u ^ 2 ≤ 2 * u ^ 3 + 1 := by
      nlinarith [sq_nonneg (u - 1)]
    have hlam23_pos : 0 < lam ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hlam_pos _
    rw [hu2, hu3] at hamgm
    have hmul := mul_le_mul_of_nonneg_right hamgm (le_of_lt (div_pos hlam23_pos (by norm_num : (0 : ℝ) < 3)))
    have hL : 3 * ((f i) ^ ((2 : ℝ) / 3) / lam ^ ((2 : ℝ) / 3)) * (lam ^ ((2 : ℝ) / 3) / 3) =
        (f i) ^ ((2 : ℝ) / 3) := by
      field_simp
    have hR : (2 * (f i / lam) + 1) * (lam ^ ((2 : ℝ) / 3) / 3) =
        (2 / 3) * (lam ^ ((2 : ℝ) / 3) / lam) * f i + (1 / 3) * lam ^ ((2 : ℝ) / 3) := by
      ring
    linarith
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have hrhs_eq :
      (2 / 3) * (lam ^ ((2 : ℝ) / 3) / lam) * T + (S.card : ℝ) * ((1 / 3) * lam ^ ((2 : ℝ) / 3)) =
        lam ^ ((2 : ℝ) / 3) * (S.card : ℝ) := by
    have hT_eq : T = lam * (S.card : ℝ) := by
      dsimp only [lam]
      exact (div_mul_cancel₀ T hcard_pos.ne').symm
    have hdiv : lam ^ ((2 : ℝ) / 3) / lam * (lam * (S.card : ℝ)) =
        lam ^ ((2 : ℝ) / 3) * (S.card : ℝ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hlam_pos.ne']
    rw [hT_eq, mul_assoc (2 / 3 : ℝ), hdiv]
    ring
  rw [hrhs_eq] at hsum
  have hfinal_eq : lam ^ ((2 : ℝ) / 3) * (S.card : ℝ) =
      (S.card : ℝ) ^ ((1 : ℝ) / 3) * T ^ ((2 : ℝ) / 3) := by
    have hLnn : 0 ≤ lam ^ ((2 : ℝ) / 3) * (S.card : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hlam_pos.le _) hcard_pos.le
    have hRnn : 0 ≤ (S.card : ℝ) ^ ((1 : ℝ) / 3) * T ^ ((2 : ℝ) / 3) :=
      mul_nonneg (Real.rpow_nonneg hcard_pos.le _) (Real.rpow_nonneg hT_pos.le _)
    apply (pow_left_inj₀ hLnn hRnn (by norm_num : (3 : ℕ) ≠ 0)).1
    have h1 : (lam ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = lam ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; norm_num
    have h2 : ((S.card : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (S.card : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le]; norm_num
    have h3 : (T ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = T ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    rw [mul_pow, mul_pow, h1, h2, h3]
    have hc_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
    dsimp only [lam]
    field_simp [hc_ne]
  linarith

/-- Every simple graph on `Fin n` admits a bipartite cut containing at least half its edges. -/
lemma exists_bipartite_cut {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ A : Finset (Fin n), G.edgeFinset.card ≤ 2 * bipEdges G.Adj A (Finset.univ \ A) := by
  let cut : Finset (Fin n) → ℕ := fun A => bipEdges G.Adj A (Finset.univ \ A)
  obtain ⟨A, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n))) cut
    ⟨∅, Finset.mem_univ _⟩
  refine ⟨A, ?_⟩
  let B : Finset (Fin n) := Finset.univ \ A
  have hA_deg : ∀ u ∈ A, G.degree u ≤ 2 * (B.filter (G.Adj u ·)).card := by
    intro u hu
    have hle : cut (A.erase u) ≤ cut A := hmax (A.erase u) (Finset.mem_univ _)
    have hsdiff : Finset.univ \ A.erase u = insert u B := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_insert, B]
      by_cases hx : x = u
      · subst hx; simp [hu]
      · simp [hx]
    have hu_notB : u ∉ B := by simp [B, hu]
    have hcut_er : cut (A.erase u) =
        ((A.erase u).filter (G.Adj · u)).card + bipEdges G.Adj (A.erase u) B := by
      dsimp only [cut]
      rw [hsdiff, bipEdges_comm, bipEdges_comm]
      exact Finset.sum_insert hu_notB
    have hcut_A : cut A = (B.filter (G.Adj u ·)).card + bipEdges G.Adj (A.erase u) B := by
      dsimp only [cut]
      exact bipEdges_erase_left G.Adj A B hu
    have hsame : (A.erase u).filter (G.Adj · u) = A.filter (G.Adj u ·) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hxA⟩, hAdj⟩; exact ⟨hxA, hAdj.symm⟩
      · rintro ⟨hxA, hAdj⟩; exact ⟨⟨(G.ne_of_adj hAdj).symm, hxA⟩, hAdj.symm⟩
    have hle_deg : (A.filter (G.Adj u ·)).card ≤ (B.filter (G.Adj u ·)).card := by
      rw [hsame] at hcut_er
      omega
    have hdeg_split : G.degree u = (A.filter (G.Adj u ·)).card + (B.filter (G.Adj u ·)).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset u = A.filter (G.Adj u ·) ∪ B.filter (G.Adj u ·) := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_univ, true_and, B]
        tauto
      have hdisj : Disjoint (A.filter (G.Adj u ·)) (B.filter (G.Adj u ·)) := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hxB).1).2 (Finset.mem_filter.1 hxA).1
      rw [hnb, Finset.card_union_of_disjoint hdisj]
    omega
  have hB_deg : ∀ v ∈ B, G.degree v ≤ 2 * (A.filter (G.Adj v ·)).card := by
    intro v hv
    have hle : cut (insert v A) ≤ cut A := hmax (insert v A) (Finset.mem_univ _)
    have hv_notA : v ∉ A := (Finset.mem_sdiff.1 hv).2
    have hsdiff : Finset.univ \ insert v A = B.erase v := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, B]
      tauto
    have hcut_ins : cut (insert v A) =
        ((B.erase v).filter (G.Adj v ·)).card + bipEdges G.Adj A (B.erase v) := by
      dsimp only [cut]
      rw [hsdiff]
      unfold bipEdges
      exact Finset.sum_insert hv_notA
    have hcut_A : cut A = (A.filter (G.Adj · v)).card + bipEdges G.Adj A (B.erase v) := by
      dsimp only [cut]
      exact bipEdges_erase_right G.Adj A B hv
    have hsame1 : (B.erase v).filter (G.Adj v ·) = B.filter (G.Adj v ·) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hxB⟩, hAdj⟩; exact ⟨hxB, hAdj⟩
      · rintro ⟨hxB, hAdj⟩; exact ⟨⟨(G.ne_of_adj hAdj).symm, hxB⟩, hAdj⟩
    have hsame2 : A.filter (G.Adj · v) = A.filter (G.Adj v ·) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.symm⟩, fun ⟨hx, h⟩ => ⟨hx, h.symm⟩⟩
    have hle_deg : (B.filter (G.Adj v ·)).card ≤ (A.filter (G.Adj v ·)).card := by
      rw [hsame1] at hcut_ins
      rw [hsame2] at hcut_A
      omega
    have hdeg_split : G.degree v = (A.filter (G.Adj v ·)).card + (B.filter (G.Adj v ·)).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset v = A.filter (G.Adj v ·) ∪ B.filter (G.Adj v ·) := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_univ, true_and, B]
        tauto
      have hdisj : Disjoint (A.filter (G.Adj v ·)) (B.filter (G.Adj v ·)) := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hxB).1).2 (Finset.mem_filter.1 hxA).1
      rw [hnb, Finset.card_union_of_disjoint hdisj]
    omega
  have hsum_deg : ∑ v : Fin n, G.degree v = ∑ u ∈ A, G.degree u + ∑ v ∈ B, G.degree v := by
    have hunion : (Finset.univ : Finset (Fin n)) = A ∪ B := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, B]
      tauto
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    conv_lhs => rw [hunion]
    exact Finset.sum_union hdisj
  have hsumA : ∑ u ∈ A, G.degree u ≤ 2 * cut A := by
    calc
      ∑ u ∈ A, G.degree u ≤ ∑ u ∈ A, 2 * (B.filter (G.Adj u ·)).card := Finset.sum_le_sum hA_deg
      _ = 2 * cut A := by rw [← Finset.mul_sum]; rfl
  have hsumB : ∑ v ∈ B, G.degree v ≤ 2 * cut A := by
    calc
      ∑ v ∈ B, G.degree v ≤ ∑ v ∈ B, 2 * (A.filter (G.Adj v ·)).card := Finset.sum_le_sum hB_deg
      _ = 2 * ∑ v ∈ B, (A.filter (G.Adj · v)).card := by
        rw [← Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        congr 1
        ext u
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hu, h⟩ => ⟨hu, h.symm⟩, fun ⟨hu, h⟩ => ⟨hu, h.symm⟩⟩
      _ = 2 * cut A := by rw [← bipEdges_comm]
  have hhand := G.sum_degrees_eq_twice_card_edges
  dsimp only [cut] at hsumA hsumB
  omega

end HolderAndCut

section Q3Reduction

open Classical

/-- Auxiliary characterization of `Q3` adjacency on `Fin 3 → Bool`. -/
lemma q3_adj_iff (c d : Fin 3 → Bool) :
    OMA.S_erdos_576.Q3.Adj c d ↔
      (c 0 ≠ d 0 ∧ c 1 = d 1 ∧ c 2 = d 2) ∨
      (c 0 = d 0 ∧ c 1 ≠ d 1 ∧ c 2 = d 2) ∨
      (c 0 = d 0 ∧ c 1 = d 1 ∧ c 2 ≠ d 2) := by
  have hcard : (Finset.univ.filter fun i : Fin 3 => c i ≠ d i).card = 1 ↔
      (c 0 ≠ d 0 ∧ c 1 = d 1 ∧ c 2 = d 2) ∨
      (c 0 = d 0 ∧ c 1 ≠ d 1 ∧ c 2 = d 2) ∨
      (c 0 = d 0 ∧ c 1 = d 1 ∧ c 2 ≠ d 2) := by
    have hrew : (Finset.univ.filter fun i : Fin 3 => c i ≠ d i).card =
        (if c 0 ≠ d 0 then 1 else 0) + (if c 1 ≠ d 1 then 1 else 0) +
        (if c 2 ≠ d 2 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
    rw [hrew]
    by_cases h0 : c 0 = d 0 <;> by_cases h1 : c 1 = d 1 <;> by_cases h2 : c 2 = d 2 <;> simp [h0, h1, h2]
  have hsymm : ((Finset.univ.filter fun i : Fin 3 => d i ≠ c i).card = 1) ↔
      ((Finset.univ.filter fun i : Fin 3 => c i ≠ d i).card = 1) := by
    have hfeq : (Finset.univ.filter fun i : Fin 3 => d i ≠ c i) =
        (Finset.univ.filter fun i : Fin 3 => c i ≠ d i) := by
      ext i; simp [ne_comm]
    rw [hfeq]
  simp only [OMA.S_erdos_576.Q3, SimpleGraph.fromRel_adj, hsymm, or_self]
  constructor
  · rintro ⟨_, h⟩; exact hcard.1 h
  · intro h
    refine ⟨?_, hcard.2 h⟩
    intro heq
    subst heq
    simp at h

/-- If `G` is `Q_3`-free and `A, B` are disjoint, then for every `u ∈ A`, `w ∈ B`,
the bipartite graph between `N_A(w) \ {u}` and `N_B(u) \ {w}` is `C_6`-free. -/
lemma no_C6_in_neighborhoods {n : ℕ} (G : SimpleGraph (Fin n))
    (hQ3 : ¬ OMA.S_erdos_576.ContainsQ3 G)
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {u w : Fin n} (hu : u ∈ A) (hw : w ∈ B) :
    ¬ HasC6 G.Adj ((A.filter (G.Adj · w)).erase u) ((B.filter (G.Adj u ·)).erase w) := by
  rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, b₁, hb₁, b₂, hb₂, b₃, hb₃,
    ha12, ha13, ha23, hb12, hb13, hb23,
    he11, he21, he22, he32, he33, he13⟩
  have ha₁_er := Finset.mem_erase.1 ha₁
  have ha₂_er := Finset.mem_erase.1 ha₂
  have ha₃_er := Finset.mem_erase.1 ha₃
  have hb₁_er := Finset.mem_erase.1 hb₁
  have hb₂_er := Finset.mem_erase.1 hb₂
  have hb₃_er := Finset.mem_erase.1 hb₃
  have ha₁_f := Finset.mem_filter.1 ha₁_er.2
  have ha₂_f := Finset.mem_filter.1 ha₂_er.2
  have ha₃_f := Finset.mem_filter.1 ha₃_er.2
  have hb₁_f := Finset.mem_filter.1 hb₁_er.2
  have hb₂_f := Finset.mem_filter.1 hb₂_er.2
  have hb₃_f := Finset.mem_filter.1 hb₃_er.2
  have hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy heq =>
    Finset.disjoint_left.1 hdisj hx (heq ▸ hy)
  -- Define the Q3 embedding: 000 -> u, 100 -> b1, 010 -> b2, 001 -> b3,
  -- 110 -> a2, 011 -> a3, 101 -> a1, 111 -> w.
  let f : (Fin 3 → Bool) → Fin n := fun c =>
    match c 0, c 1, c 2 with
    | false, false, false => u
    | true,  false, false => b₁
    | false, true,  false => b₂
    | false, false, true  => b₃
    | true,  true,  false => a₂
    | false, true,  true  => a₃
    | true,  false, true  => a₁
    | true,  true,  true  => w
  -- Pairwise distinctness of the 8 vertices
  have hu_w  : u ≠ w  := hAB u hu w hw
  have hu_b₁ : u ≠ b₁ := hAB u hu b₁ hb₁_f.1
  have hu_b₂ : u ≠ b₂ := hAB u hu b₂ hb₂_f.1
  have hu_b₃ : u ≠ b₃ := hAB u hu b₃ hb₃_f.1
  have ha₁_w  : a₁ ≠ w  := hAB a₁ ha₁_f.1 w hw
  have ha₂_w  : a₂ ≠ w  := hAB a₂ ha₂_f.1 w hw
  have ha₃_w  : a₃ ≠ w  := hAB a₃ ha₃_f.1 w hw
  have ha₁_b₁ : a₁ ≠ b₁ := hAB a₁ ha₁_f.1 b₁ hb₁_f.1
  have ha₁_b₂ : a₁ ≠ b₂ := hAB a₁ ha₁_f.1 b₂ hb₂_f.1
  have ha₁_b₃ : a₁ ≠ b₃ := hAB a₁ ha₁_f.1 b₃ hb₃_f.1
  have ha₂_b₁ : a₂ ≠ b₁ := hAB a₂ ha₂_f.1 b₁ hb₁_f.1
  have ha₂_b₂ : a₂ ≠ b₂ := hAB a₂ ha₂_f.1 b₂ hb₂_f.1
  have ha₂_b₃ : a₂ ≠ b₃ := hAB a₂ ha₂_f.1 b₃ hb₃_f.1
  have ha₃_b₁ : a₃ ≠ b₁ := hAB a₃ ha₃_f.1 b₁ hb₁_f.1
  have ha₃_b₂ : a₃ ≠ b₂ := hAB a₃ ha₃_f.1 b₂ hb₂_f.1
  have ha₃_b₃ : a₃ ≠ b₃ := hAB a₃ ha₃_f.1 b₃ hb₃_f.1
  have ha₁_u : a₁ ≠ u := ha₁_er.1
  have ha₂_u : a₂ ≠ u := ha₂_er.1
  have ha₃_u : a₃ ≠ u := ha₃_er.1
  have hb₁_w : b₁ ≠ w := hb₁_er.1
  have hb₂_w : b₂ ≠ w := hb₂_er.1
  have hb₃_w : b₃ ≠ w := hb₃_er.1
  have hf_inj : Function.Injective f := by
    intro c d hcd
    have hcd' : (match c 0, c 1, c 2 with
      | false, false, false => u
      | true,  false, false => b₁
      | false, true,  false => b₂
      | false, false, true  => b₃
      | true,  true,  false => a₂
      | false, true,  true  => a₃
      | true,  false, true  => a₁
      | true,  true,  true  => w) =
      (match d 0, d 1, d 2 with
      | false, false, false => u
      | true,  false, false => b₁
      | false, true,  false => b₂
      | false, false, true  => b₃
      | true,  true,  false => a₂
      | false, true,  true  => a₃
      | true,  false, true  => a₁
      | true,  true,  true  => w) := hcd
    have hbool : c 0 = d 0 ∧ c 1 = d 1 ∧ c 2 = d 2 := by
      cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;>
        cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;>
        simp only [hc0, hc1, hc2, hd0, hd1, hd2] at hcd' ⊢ <;>
        first
        | exact ⟨trivial, trivial, trivial⟩
        | exact absurd hcd' (by assumption)
        | exact absurd hcd'.symm (by assumption)
    funext i
    fin_cases i
    · exact hbool.1
    · exact hbool.2.1
    · exact hbool.2.2
  have hf_adj : ∀ c d, OMA.S_erdos_576.Q3.Adj c d → G.Adj (f c) (f d) := by
    intro c d hcd
    rw [q3_adj_iff] at hcd
    have hub₁ : G.Adj u b₁ := hb₁_f.2
    have hub₂ : G.Adj u b₂ := hb₂_f.2
    have hub₃ : G.Adj u b₃ := hb₃_f.2
    have ha₁w : G.Adj a₁ w := ha₁_f.2
    have ha₂w : G.Adj a₂ w := ha₂_f.2
    have ha₃w : G.Adj a₃ w := ha₃_f.2
    dsimp only [f]
    cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;>
      cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;>
      simp only [hc0, hc1, hc2, hd0, hd1, hd2, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
        not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
        or_self, or_false, false_or] at hcd ⊢ <;>
      first
      | exact False.elim hcd
      | assumption
      | exact SimpleGraph.Adj.symm (by assumption)
  exact hQ3 ⟨f, hf_inj, hf_adj⟩

/-- Double counting 3-edge paths in a bipartite graph `(A, B)`. -/
lemma sum_neighborhood_bipEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    ∑ u ∈ A, ∑ w ∈ B,
      bipEdges G.Adj ((A.filter (G.Adj · w)).erase u) ((B.filter (G.Adj u ·)).erase w) =
    ∑ x ∈ A, ∑ y ∈ B.filter (G.Adj x ·),
      ((A.filter (G.Adj · y)).card - 1) * ((B.filter (G.Adj x ·)).card - 1) := by
  have hlhs : ∀ u ∈ A, ∀ w ∈ B,
      bipEdges G.Adj ((A.filter (G.Adj · w)).erase u) ((B.filter (G.Adj u ·)).erase w) =
        ∑ x ∈ A, ∑ y ∈ B,
          if (x ≠ u ∧ G.Adj x w ∧ y ≠ w ∧ G.Adj u y ∧ G.Adj x y) then 1 else 0 := by
    intro u _ w _
    unfold bipEdges
    have h1 : ∀ x, (((B.filter (G.Adj u ·)).erase w).filter (G.Adj x ·)).card =
        ∑ y ∈ B, if (y ≠ w ∧ G.Adj u y ∧ G.Adj x y) then 1 else 0 := by
      intro x
      rw [Finset.card_filter]
      have hsub : ((B.filter (G.Adj u ·)).erase w) =
          B.filter (fun y => y ≠ w ∧ G.Adj u y) := by
        ext y; simp [and_left_comm]
      rw [hsub, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h1 : y ≠ w ∧ G.Adj u y <;> by_cases h2 : G.Adj x y <;> simp [h1, h2]
    simp_rw [h1]
    have hsubA : (A.filter (G.Adj · w)).erase u = A.filter (fun x => x ≠ u ∧ G.Adj x w) := by
      ext x; simp [and_left_comm]
    rw [hsubA, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ≠ u ∧ G.Adj x w
    · rw [if_pos hx]
      apply Finset.sum_congr rfl
      intro y _
      simp [hx.1, hx.2]
    · simp only [hx, if_false]
      symm
      apply Finset.sum_eq_zero
      intro y _
      have hneg : ¬ (x ≠ u ∧ G.Adj x w ∧ y ≠ w ∧ G.Adj u y ∧ G.Adj x y) :=
        fun h => hx ⟨h.1, h.2.1⟩
      simp only [hneg, if_false]
  have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → ℕ,
      ∑ u ∈ A, ∑ w ∈ B, ∑ x ∈ A, ∑ y ∈ B, f u w x y =
      ∑ x ∈ A, ∑ y ∈ B, ∑ u ∈ A, ∑ w ∈ B, f u w x y := by
    intro f
    trans (∑ u ∈ A, ∑ x ∈ A, ∑ w ∈ B, ∑ y ∈ B, f u w x y)
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    trans (∑ x ∈ A, ∑ u ∈ A, ∑ w ∈ B, ∑ y ∈ B, f u w x y)
    · exact Finset.sum_comm
    trans (∑ x ∈ A, ∑ u ∈ A, ∑ y ∈ B, ∑ w ∈ B, f u w x y)
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  calc
    ∑ u ∈ A, ∑ w ∈ B,
        bipEdges G.Adj ((A.filter (G.Adj · w)).erase u) ((B.filter (G.Adj u ·)).erase w)
      = ∑ u ∈ A, ∑ w ∈ B, ∑ x ∈ A, ∑ y ∈ B,
          if (x ≠ u ∧ G.Adj x w ∧ y ≠ w ∧ G.Adj u y ∧ G.Adj x y) then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro w hw
        exact hlhs u hu w hw
    _ = ∑ x ∈ A, ∑ y ∈ B, ∑ u ∈ A, ∑ w ∈ B,
          if (x ≠ u ∧ G.Adj x w ∧ y ≠ w ∧ G.Adj u y ∧ G.Adj x y) then (1 : ℕ) else 0 :=
        hswap (fun u w x y => if (x ≠ u ∧ G.Adj x w ∧ y ≠ w ∧ G.Adj u y ∧ G.Adj x y) then 1 else 0)
    _ = ∑ x ∈ A, ∑ y ∈ B.filter (G.Adj x ·),
          ((A.filter (G.Adj · y)).card - 1) * ((B.filter (G.Adj x ·)).card - 1) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hxy : G.Adj x y
        · simp only [hxy, if_true, and_true]
          have hfact :
              (∑ u ∈ A, ∑ w ∈ B, if (x ≠ u ∧ G.Adj x w ∧ y ≠ w ∧ G.Adj u y) then (1 : ℕ) else 0) =
              (∑ u ∈ A, if (x ≠ u ∧ G.Adj u y) then (1 : ℕ) else 0) *
              (∑ w ∈ B, if (y ≠ w ∧ G.Adj x w) then (1 : ℕ) else 0) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            apply Finset.sum_congr rfl
            intro w _
            by_cases h1 : x ≠ u ∧ G.Adj u y <;> by_cases h2 : y ≠ w ∧ G.Adj x w <;>
              simp [h1, h2] <;> tauto
          rw [hfact]
          have hAeq : (∑ u ∈ A, if (x ≠ u ∧ G.Adj u y) then (1 : ℕ) else 0) =
              (A.filter (G.Adj · y)).card - 1 := by
            rw [← Finset.card_filter]
            have hset : A.filter (fun u => x ≠ u ∧ G.Adj u y) =
                (A.filter (G.Adj · y)).erase x := by
              ext u; simp [ne_comm, and_left_comm]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hx, hxy⟩)]
          have hBeq : (∑ w ∈ B, if (y ≠ w ∧ G.Adj x w) then (1 : ℕ) else 0) =
              (B.filter (G.Adj x ·)).card - 1 := by
            rw [← Finset.card_filter]
            have hset : B.filter (fun w => y ≠ w ∧ G.Adj x w) =
                (B.filter (G.Adj x ·)).erase y := by
              ext w; simp [ne_comm, and_left_comm]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hy, hxy⟩)]
          rw [hAeq, hBeq]
        · simp only [hxy, if_false, and_false, Finset.sum_const_zero]

/-- Pure real-algebra finish for the `Q_3` edge bound. -/
lemma real_q3_algebra {n e : ℝ} (hn1 : 1 ≤ n) (he : 0 < e)
    (hmain : e ^ 3 / (64 * n ^ 2) ≤
      12 * (n ^ ((1 : ℝ) / 3) * e ^ ((2 : ℝ) / 3)) ^ 2 + 40 * n * e) :
    e ≤ 82 * n ^ ((8 : ℝ) / 5) := by
  have hn_pos : 0 < n := by linarith
  have hn85_pow5 : (n ^ ((8 : ℝ) / 5)) ^ (5 : ℕ) = n ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  by_cases hcase : e ^ 3 / (128 * n ^ 2) ≤ 12 * (n ^ ((1 : ℝ) / 3) * e ^ ((2 : ℝ) / 3)) ^ 2
  · have h1 : e ^ 3 ≤ 1536 * n ^ 2 * (n ^ ((1 : ℝ) / 3) * e ^ ((2 : ℝ) / 3)) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hcase
      linarith
    have hcube : (e ^ 3) ^ (3 : ℕ) ≤
        (1536 * n ^ 2 * (n ^ ((1 : ℝ) / 3) * e ^ ((2 : ℝ) / 3)) ^ 2) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1 3
    have hrhs_pow :
        (1536 * n ^ 2 * (n ^ ((1 : ℝ) / 3) * e ^ ((2 : ℝ) / 3)) ^ 2) ^ (3 : ℕ) =
          1536 ^ 3 * n ^ 8 * e ^ 4 := by
      have hn13 : (n ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = n ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have he23 : (e ^ ((2 : ℝ) / 3)) ^ (6 : ℕ) = e ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
      calc
        (1536 * n ^ 2 * (n ^ ((1 : ℝ) / 3) * e ^ ((2 : ℝ) / 3)) ^ 2) ^ (3 : ℕ)
          = 1536 ^ 3 * n ^ 6 * ((n ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) * (e ^ ((2 : ℝ) / 3)) ^ (6 : ℕ)) := by
            ring
        _ = 1536 ^ 3 * n ^ 6 * (n ^ 2 * e ^ 4) := by rw [hn13, he23]
        _ = 1536 ^ 3 * n ^ 8 * e ^ 4 := by ring
    rw [hrhs_pow] at hcube
    have hpow5 : e ^ 5 ≤ 1536 ^ 3 * n ^ 8 := by
      have hrew : (e ^ 3) ^ (3 : ℕ) = e ^ 5 * e ^ 4 := by ring
      rw [hrew] at hcube
      exact le_of_mul_le_mul_right hcube (by positivity)
    apply le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, hn85_pow5]
    exact le_trans hpow5 (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · have hsplit : e ^ 3 / (64 * n ^ 2) = e ^ 3 / (128 * n ^ 2) + e ^ 3 / (128 * n ^ 2) := by ring
    have hcase2 : e ^ 3 / (128 * n ^ 2) ≤ 40 * n * e := by linarith
    rw [div_le_iff₀ (by positivity)] at hcase2
    have hsq : e ^ 2 ≤ 5120 * n ^ 3 := by
      have hrew : e ^ 3 = e ^ 2 * e := by ring
      have hrew2 : 40 * n * e * (128 * n ^ 2) = (5120 * n ^ 3) * e := by ring
      rw [hrew, hrew2] at hcase2
      exact le_of_mul_le_mul_right hcase2 he
    apply le_of_pow_le_pow_left₀ (by norm_num : (10 : ℕ) ≠ 0) (by positivity)
    have h10 : (e ^ 2) ^ (5 : ℕ) ≤ (5120 * n ^ 3) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hsq 5
    have hn15_16 : n ^ (15 : ℕ) ≤ n ^ (16 : ℕ) := pow_le_pow_right₀ hn1 (by norm_num)
    have hrhs10 : (82 * n ^ ((8 : ℝ) / 5)) ^ (10 : ℕ) = 82 ^ 10 * n ^ (16 : ℕ) := by
      have hpow10 : (n ^ ((8 : ℝ) / 5)) ^ (10 : ℕ) = n ^ (16 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [mul_pow, hpow10]
    rw [hrhs10]
    calc
      e ^ (10 : ℕ) = (e ^ 2) ^ (5 : ℕ) := by ring
      _ ≤ (5120 * n ^ 3) ^ (5 : ℕ) := h10
      _ = 5120 ^ 5 * n ^ (15 : ℕ) := by ring
      _ ≤ 82 ^ 10 * n ^ (15 : ℕ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 82 ^ 10 * n ^ (16 : ℕ) := mul_le_mul_of_nonneg_left hn15_16 (by norm_num)

/-- Upper bound on the 3-edge path sum in a `Q_3`-free bipartite graph `(A', B')`. -/
lemma p3_sum_upper_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hQ3 : ¬ OMA.S_erdos_576.ContainsQ3 G)
    {A' B' : Finset (Fin n)} (hdisj : Disjoint A' B')
    (hA'_le : (A'.card : ℝ) ≤ (n : ℝ)) (hB'_le : (B'.card : ℝ) ≤ (n : ℝ)) :
    ((∑ u ∈ A', ∑ w ∈ B',
      bipEdges G.Adj ((A'.filter (G.Adj · w)).erase u)
        ((B'.filter (G.Adj u ·)).erase w) : ℕ) : ℝ) ≤
      12 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (bipEdges G.Adj A' B' : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 +
      40 * (n : ℝ) * (bipEdges G.Adj A' B' : ℝ) := by
  push_cast
  have hpt : ∀ u ∈ A', ∀ w ∈ B',
      (bipEdges G.Adj ((A'.filter (G.Adj · w)).erase u)
        ((B'.filter (G.Adj u ·)).erase w) : ℝ) ≤
        12 * ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) *
          ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3) +
        24 * ((A'.filter (G.Adj · w)).card : ℝ) +
        16 * ((B'.filter (G.Adj u ·)).card : ℝ) := by
    intro u hu w hw
    have hnoC6 := no_C6_in_neighborhoods G hQ3 hdisj hu hw
    have hc6 := c6_free_bipEdges_bound G.Adj
      ((A'.filter (G.Adj · w)).erase u) ((B'.filter (G.Adj u ·)).erase w) hnoC6
    have hcardA : (((A'.filter (G.Adj · w)).erase u).card : ℝ) ≤
        ((A'.filter (G.Adj · w)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have hcardB : (((B'.filter (G.Adj u ·)).erase w).card : ℝ) ≤
        ((B'.filter (G.Adj u ·)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have hrA : (((A'.filter (G.Adj · w)).erase u).card : ℝ) ^ ((2 : ℝ) / 3) ≤
        ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcardA (by norm_num)
    have hrB : (((B'.filter (G.Adj u ·)).erase w).card : ℝ) ^ ((2 : ℝ) / 3) ≤
        ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcardB (by norm_num)
    have hmul :
        12 * (((A'.filter (G.Adj · w)).erase u).card : ℝ) ^ ((2 : ℝ) / 3) *
          (((B'.filter (G.Adj u ·)).erase w).card : ℝ) ^ ((2 : ℝ) / 3) ≤
        12 * ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) *
          ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3) := by
      calc
        12 * (((A'.filter (G.Adj · w)).erase u).card : ℝ) ^ ((2 : ℝ) / 3) *
            (((B'.filter (G.Adj u ·)).erase w).card : ℝ) ^ ((2 : ℝ) / 3)
          = 12 * ((((A'.filter (G.Adj · w)).erase u).card : ℝ) ^ ((2 : ℝ) / 3) *
              (((B'.filter (G.Adj u ·)).erase w).card : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ ≤ 12 * (((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) *
              ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hrA hrB (by positivity) (by positivity)) (by norm_num)
        _ = 12 * ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) *
              ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3) := by ring
    linarith
  have hsum_le :
      ∑ u ∈ A', ∑ w ∈ B',
        (bipEdges G.Adj ((A'.filter (G.Adj · w)).erase u)
          ((B'.filter (G.Adj u ·)).erase w) : ℝ) ≤
      ∑ u ∈ A', ∑ w ∈ B',
        (12 * ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) *
            ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3) +
          24 * ((A'.filter (G.Adj · w)).card : ℝ) +
          16 * ((B'.filter (G.Adj u ·)).card : ℝ)) := by
    apply Finset.sum_le_sum
    intro u hu
    exact Finset.sum_le_sum (hpt u hu)
  have hsumA_deg : ∑ u ∈ A', ((B'.filter (G.Adj u ·)).card : ℝ) = (bipEdges G.Adj A' B' : ℝ) := by
    unfold bipEdges; rw [Nat.cast_sum]
  have hsumB_deg : ∑ w ∈ B', ((A'.filter (G.Adj · w)).card : ℝ) = (bipEdges G.Adj A' B' : ℝ) := by
    rw [bipEdges_comm G.Adj A' B', Nat.cast_sum]
  have hholdA :
      ∑ u ∈ A', ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3) ≤
        (n : ℝ) ^ ((1 : ℝ) / 3) * (bipEdges G.Adj A' B' : ℝ) ^ ((2 : ℝ) / 3) := by
    calc
      ∑ u ∈ A', ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3)
        ≤ (A'.card : ℝ) ^ ((1 : ℝ) / 3) *
            (∑ u ∈ A', ((B'.filter (G.Adj u ·)).card : ℝ)) ^ ((2 : ℝ) / 3) :=
          sum_rpow_two_thirds_le A' _ (fun _ _ => Nat.cast_nonneg _)
      _ = (A'.card : ℝ) ^ ((1 : ℝ) / 3) * (bipEdges G.Adj A' B' : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [hsumA_deg]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (bipEdges G.Adj A' B' : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hA'_le (by norm_num)) (by positivity)
  have hholdB :
      ∑ w ∈ B', ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) ≤
        (n : ℝ) ^ ((1 : ℝ) / 3) * (bipEdges G.Adj A' B' : ℝ) ^ ((2 : ℝ) / 3) := by
    calc
      ∑ w ∈ B', ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3)
        ≤ (B'.card : ℝ) ^ ((1 : ℝ) / 3) *
            (∑ w ∈ B', ((A'.filter (G.Adj · w)).card : ℝ)) ^ ((2 : ℝ) / 3) :=
          sum_rpow_two_thirds_le B' _ (fun _ _ => Nat.cast_nonneg _)
      _ = (B'.card : ℝ) ^ ((1 : ℝ) / 3) * (bipEdges G.Adj A' B' : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [hsumB_deg]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (bipEdges G.Adj A' B' : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hB'_le (by norm_num)) (by positivity)
  have hterm1 :
      ∑ u ∈ A', ∑ w ∈ B',
        12 * ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) *
          ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3) =
      12 * (∑ u ∈ A', ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3)) *
        (∑ w ∈ B', ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3)) := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  have hterm2 :
      ∑ u ∈ A', ∑ w ∈ B', 24 * ((A'.filter (G.Adj · w)).card : ℝ) =
        24 * (A'.card : ℝ) * (bipEdges G.Adj A' B' : ℝ) := by
    simp_rw [← Finset.mul_sum, hsumB_deg, Finset.sum_const, nsmul_eq_mul]
    ring
  have hterm3 :
      ∑ u ∈ A', ∑ w ∈ B', 16 * ((B'.filter (G.Adj u ·)).card : ℝ) =
        16 * (B'.card : ℝ) * (bipEdges G.Adj A' B' : ℝ) := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsumA_deg]
    ring
  have hexpand :
      ∑ u ∈ A', ∑ w ∈ B',
        (12 * ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3) *
            ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3) +
          24 * ((A'.filter (G.Adj · w)).card : ℝ) +
          16 * ((B'.filter (G.Adj u ·)).card : ℝ)) =
      12 * (∑ u ∈ A', ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3)) *
        (∑ w ∈ B', ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3)) +
      24 * (A'.card : ℝ) * (bipEdges G.Adj A' B' : ℝ) +
      16 * (B'.card : ℝ) * (bipEdges G.Adj A' B' : ℝ) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hterm1, hterm2, hterm3]
  rw [hexpand] at hsum_le
  have hprod_le :
      12 * (∑ u ∈ A', ((B'.filter (G.Adj u ·)).card : ℝ) ^ ((2 : ℝ) / 3)) *
        (∑ w ∈ B', ((A'.filter (G.Adj · w)).card : ℝ) ^ ((2 : ℝ) / 3)) ≤
      12 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (bipEdges G.Adj A' B' : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hholdA hholdB (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      (by norm_num)
  have he''_nn : (0 : ℝ) ≤ (bipEdges G.Adj A' B' : ℝ) := Nat.cast_nonneg _
  have hlin_le :
      24 * (A'.card : ℝ) * (bipEdges G.Adj A' B' : ℝ) +
        16 * (B'.card : ℝ) * (bipEdges G.Adj A' B' : ℝ) ≤
        40 * (n : ℝ) * (bipEdges G.Adj A' B' : ℝ) := by
    nlinarith
  linarith

/-- Main bound for a single `Q_3`-free graph on `Fin n` (`n ≥ 1`): at most `220 * n^(8/5)` edges. -/
lemma card_edges_le_of_not_containsQ3 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hQ3 : ¬ OMA.S_erdos_576.ContainsQ3 G) :
    (G.edgeFinset.card : ℝ) ≤ 220 * (n : ℝ) ^ ((8 : ℝ) / 5) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn85_pow5 : ((n : ℝ) ^ ((8 : ℝ) / 5)) ^ (5 : ℕ) = (n : ℝ) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  obtain ⟨A, hcut⟩ := exists_bipartite_cut G
  set B : Finset (Fin n) := Finset.univ \ A
  set e' : ℕ := bipEdges G.Adj A B
  by_cases hsmall : e' < 8 * n
  · have hm : (G.edgeFinset.card : ℝ) ≤ 16 * (n : ℝ) := by
      exact_mod_cast (show G.edgeFinset.card ≤ 16 * n by omega)
    have hpow : (16 * (n : ℝ)) ≤ 220 * (n : ℝ) ^ ((8 : ℝ) / 5) := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow, mul_pow, hn85_pow5]
      have hn58 : (n : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (8 : ℕ) :=
        pow_le_pow_right₀ hn_ge1 (by norm_num)
      calc
        16 ^ 5 * (n : ℝ) ^ (5 : ℕ) ≤ 220 ^ 5 * (n : ℝ) ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ 220 ^ 5 * (n : ℝ) ^ (8 : ℕ) :=
          mul_le_mul_of_nonneg_left hn58 (by norm_num)
    linarith
  have hge8n : 8 * n ≤ e' := Nat.le_of_not_lt hsmall
  have hAB_card : A.card + B.card = n := by
    have h1 : A ∪ B = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, B]; tauto
    have h2 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint Finset.disjoint_sdiff
    rw [← h2, h1, Finset.card_univ, Fintype.card_fin]
  set α : ℝ := (e' : ℝ) / (4 * (n : ℝ))
  have hα_ge2 : 2 ≤ α := by
    dsimp only [α]
    rw [le_div_iff₀ (by positivity)]
    have : (8 * n : ℝ) ≤ (e' : ℝ) := by exact_mod_cast hge8n
    linarith
  have hcore_pos : 0 < (e' : ℝ) - α * A.card - α * B.card := by
    have hsumAB : (A.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hAB_card
    have hαn : α * (n : ℝ) = (e' : ℝ) / 4 := by dsimp only [α]; field_simp
    have he'_pos : (0 : ℝ) < (e' : ℝ) := by
      have : (8 * n : ℝ) ≤ (e' : ℝ) := by exact_mod_cast hge8n
      linarith
    nlinarith
  obtain ⟨A', hA'sub, B', hB'sub, hcore_val, _, _, hdegA', hdegB'⟩ :=
    exists_bipartite_core G.Adj A B (by linarith) (by linarith) hcore_pos
  set e'' : ℕ := bipEdges G.Adj A' B'
  have he''_le : (e'' : ℝ) ≤ (e' : ℝ) := by
    exact_mod_cast bipEdges_mono G.Adj hA'sub hB'sub
  have he''_ge : (3 / 4 : ℝ) * (e' : ℝ) ≤ (e'' : ℝ) := by
    have hsumAB : (A.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hAB_card
    have hαn : α * (n : ℝ) = (e' : ℝ) / 4 := by dsimp only [α]; field_simp
    have hnnA : 0 ≤ α * (A'.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hnnB : 0 ≤ α * (B'.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith
  have he''_pos : (0 : ℝ) < (e'' : ℝ) := by
    have : (8 * n : ℝ) ≤ (e' : ℝ) := by exact_mod_cast hge8n
    linarith
  have hA'B'_disj : Disjoint A' B' :=
    Disjoint.mono hA'sub hB'sub Finset.disjoint_sdiff
  have hA'_le_n : (A'.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card hA'sub).trans (by omega : A.card ≤ n)
  have hB'_le_n : (B'.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card hB'sub).trans (by omega : B.card ≤ n)
  -- Lower bound on the P_3 sum
  have hP3_lb :
      (e'' : ℝ) ^ 3 / (64 * (n : ℝ) ^ 2) ≤
        ((∑ u ∈ A', ∑ w ∈ B',
          bipEdges G.Adj ((A'.filter (G.Adj · w)).erase u)
            ((B'.filter (G.Adj u ·)).erase w) : ℕ) : ℝ) := by
    rw [sum_neighborhood_bipEdges G A' B']
    have hle_α : (e'' : ℝ) / (8 * (n : ℝ)) ≤ α / 2 := by
      have hαhalf : α / 2 = (e' : ℝ) / (8 * (n : ℝ)) := by dsimp only [α]; ring
      rw [hαhalf]
      exact div_le_div_of_nonneg_right he''_le (by positivity)
    have hterm : ∀ x ∈ A', ∀ y ∈ B'.filter (G.Adj x ·),
        ((e'' : ℝ) / (8 * (n : ℝ))) ^ 2 ≤
          ((((A'.filter (G.Adj · y)).card - 1) * ((B'.filter (G.Adj x ·)).card - 1) : ℕ) : ℝ) := by
      intro x hx y hy
      have hyB' := (Finset.mem_filter.1 hy).1
      have hdx : α ≤ ((B'.filter (G.Adj x ·)).card : ℝ) := hdegA' x hx
      have hdy : α ≤ ((A'.filter (G.Adj · y)).card : ℝ) := hdegB' y hyB'
      have hdx1 : 1 ≤ (B'.filter (G.Adj x ·)).card := by
        exact_mod_cast (by linarith : (1 : ℝ) ≤ ((B'.filter (G.Adj x ·)).card : ℝ))
      have hdy1 : 1 ≤ (A'.filter (G.Adj · y)).card := by
        exact_mod_cast (by linarith : (1 : ℝ) ≤ ((A'.filter (G.Adj · y)).card : ℝ))
      have hdx_sub : (e'' : ℝ) / (8 * (n : ℝ)) ≤ (((B'.filter (G.Adj x ·)).card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hdx1, Nat.cast_one]
        linarith
      have hdy_sub : (e'' : ℝ) / (8 * (n : ℝ)) ≤ (((A'.filter (G.Adj · y)).card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hdy1, Nat.cast_one]
        linarith
      rw [Nat.cast_mul, sq]
      exact mul_le_mul hdy_sub hdx_sub (by positivity) (by positivity)
    calc
      (e'' : ℝ) ^ 3 / (64 * (n : ℝ) ^ 2)
        = (e'' : ℝ) * ((e'' : ℝ) / (8 * (n : ℝ))) ^ 2 := by ring
      _ = ∑ x ∈ A', ∑ _y ∈ B'.filter (G.Adj x ·), ((e'' : ℝ) / (8 * (n : ℝ))) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        congr 1
        dsimp only [e'', bipEdges]
        rw [Nat.cast_sum]
      _ ≤ ∑ x ∈ A', ∑ y ∈ B'.filter (G.Adj x ·),
            ((((A'.filter (G.Adj · y)).card - 1) * ((B'.filter (G.Adj x ·)).card - 1) : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact Finset.sum_le_sum (hterm x hx)
      _ = ((∑ x ∈ A', ∑ y ∈ B'.filter (G.Adj x ·),
            ((A'.filter (G.Adj · y)).card - 1) * ((B'.filter (G.Adj x ·)).card - 1) : ℕ) : ℝ) := by
        push_cast; rfl
  have hP3_ub := p3_sum_upper_bound G hQ3 hA'B'_disj hA'_le_n hB'_le_n
  have hmain :
      (e'' : ℝ) ^ 3 / (64 * (n : ℝ) ^ 2) ≤
        12 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (e'' : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 +
        40 * (n : ℝ) * (e'' : ℝ) := le_trans hP3_lb hP3_ub
  have he''_bound : (e'' : ℝ) ≤ 82 * (n : ℝ) ^ ((8 : ℝ) / 5) :=
    real_q3_algebra hn_ge1 he''_pos hmain
  have hm_le : (G.edgeFinset.card : ℝ) ≤ 2 * (e' : ℝ) := by exact_mod_cast hcut
  linarith

/-- Translating the edge bound to `OMA.S_erdos_576.ex n` for all `n ≥ 1`. -/
lemma ex_le_const_mul_rpow (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_erdos_576.ex n : ℝ) ≤ 220 * (n : ℝ) ^ ((8 : ℝ) / 5) := by
  let S : Set ℕ :=
    {k : ℕ | ∃ G : SimpleGraph (Fin n), ¬ OMA.S_erdos_576.ContainsQ3 G ∧ Nat.card G.edgeSet = k}
  have hS_ne : S.Nonempty := by
    refine ⟨0, ⊥, ?_, ?_⟩
    · rintro ⟨f, _, hadj⟩
      have hq : OMA.S_erdos_576.Q3.Adj (fun _ => false) (fun i => decide (i = 0)) := by
        rw [q3_adj_iff]
        left
        decide
      exact hadj _ _ hq
    · simp
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro k ⟨G, _, rfl⟩
    rw [Nat.card_coe_set_eq]
    have hfin : G.edgeSet.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card G.edgeSet hfin]
    exact Finset.card_le_univ _
  have hmem : OMA.S_erdos_576.ex n ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨G, hQ3, hcard⟩ := hmem
  have hcard_eq : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  rw [← hcard, hcard_eq]
  exact card_edges_le_of_not_containsQ3 hn G hQ3

end Q3Reduction

end Erdos576H1

theorem OMA.solution : OMA.R_erdos_576_R1.H1 := by
  refine ⟨220, by norm_num, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  exact Erdos576H1.ex_le_const_mul_rpow n hn
