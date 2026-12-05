import OMAStatements.S_opg_strong_colorability
import Mathlib

namespace OMA.R_opg_strong_colorability_R1

open OMA.S_opg_strong_colorability SimpleGraph

/-- Any graph with `|V| ≤ r` is strongly `r`-colorable by assigning distinct colors to all vertices. -/
lemma small_card_strongly_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (hcard : Fintype.card V ≤ r) :
    IsStronglyColorable G r := by
  intro part _
  let e := Fintype.equivFin V
  refine ⟨fun v => ⟨(e v).val, lt_of_lt_of_le (e v).isLt hcard⟩, ?_, ?_⟩
  · intro u v huv heq
    apply G.ne_of_adj huv
    apply e.injective
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro u v _ hne heq
    apply hne
    apply e.injective
    exact Fin.ext (by simpa using congrArg Fin.val heq)

private lemma exists_walk_dist {V : Type} (H : SimpleGraph V) {r v : V} (hr : H.Reachable r v) :
    ∃ p : H.Walk r v, p.length = H.dist r v := by
  classical
  obtain ⟨p⟩ := hr
  have hne : (Set.range (Walk.length : H.Walk r v → ℕ)).Nonempty := ⟨p.length, p, rfl⟩
  have hmem := Nat.sInf_mem hne
  rw [← H.dist_eq_sInf] at hmem
  exact hmem

private lemma walk_cons_snoc {V : Type} {H : SimpleGraph V} :
    ∀ {a b : V} (w : H.Walk a b), 2 ≤ w.length →
      ∃ (c d : V) (h₁ : H.Adj a c) (mid : H.Walk c d) (h₂ : H.Adj d b),
        w = Walk.cons h₁ (mid.append (Walk.cons h₂ Walk.nil))
  | _, _, .nil, hlen => by simp at hlen
  | _, _, .cons _ .nil, hlen => by simp at hlen
  | _, _, .cons h₁ (.cons h₂ .nil), _ => ⟨_, _, h₁, Walk.nil, h₂, rfl⟩
  | _, _, .cons h₁ (.cons h₂ (.cons h₃ rest)), _ => by
      have hlen' : 2 ≤ (Walk.cons h₂ (Walk.cons h₃ rest)).length := by simp
      obtain ⟨c', d', hc, mid, hd, heq⟩ := walk_cons_snoc (Walk.cons h₂ (Walk.cons h₃ rest)) hlen'
      rw [heq]
      exact ⟨_, d', h₁, Walk.cons hc mid, hd, rfl⟩

private lemma walk_append_cons_nil {V : Type} {H : SimpleGraph V} {a b c d : V}
    (p : H.Walk a b) (h : H.Adj b c) (q : H.Walk c d) :
    p.append (Walk.cons h q) = (p.append (Walk.cons h Walk.nil)).append q := by
  induction p with
  | nil => rfl
  | cons hp p' ih => exact congrArg (Walk.cons hp) (ih h)

private lemma no_odd_closed_walk_of_two_matchings {V : Type}
    (M₁ M₂ : SimpleGraph V)
    (hM₁ : ∀ x y z, M₁.Adj x y → M₁.Adj x z → y = z)
    (hM₂ : ∀ x y z, M₂.Adj x y → M₂.Adj x z → y = z) :
    ¬ ∃ (x : V) (w : (M₁ ⊔ M₂).Walk x x), w.length % 2 = 1 := by
  classical
  let H := M₁ ⊔ M₂
  intro hex
  have hexL : ∃ L : ℕ, L % 2 = 1 ∧ ∃ (x : V) (w : H.Walk x x), w.length = L := by
    rcases hex with ⟨x, w, hw⟩
    exact ⟨w.length, hw, x, w, rfl⟩
  let L₀ := Nat.find hexL
  have hL₀ := Nat.find_spec hexL
  rcases hL₀ with ⟨hL₀_odd, x₀, w₀, hw₀⟩
  have hmin : ∀ {y : V} (w : H.Walk y y), w.length % 2 = 1 → L₀ ≤ w.length := by
    intro y w hw
    exact Nat.find_min' hexL ⟨hw, y, w, rfl⟩
  have h_no_bt_mid : ∀ {a : V} (pre : H.Walk x₀ a) {b c : V}
      (h₁ : H.Adj a b) (h₂ : H.Adj b c) (post : H.Walk c x₀),
      w₀ = pre.append (Walk.cons h₁ (Walk.cons h₂ post)) → a ≠ c := by
    intro a pre b c h₁ h₂ post heq hac
    subst hac
    let w' : H.Walk x₀ x₀ := pre.append post
    have hlen : w'.length + 2 = w₀.length := by
      rw [heq]
      simp [Walk.length_append, w']
      omega
    have hodd' : w'.length % 2 = 1 := by omega
    have hle := hmin w' hodd'
    omega
  have hw₀_ge2 : 2 ≤ w₀.length := by
    cases w₀ with
    | nil => simp at hw₀; omega
    | @cons _ b _ h₁ rest =>
      cases rest with
      | nil => exact absurd h₁ (H.loopless.irrefl x₀)
      | @cons _ c _ h₂ rest2 => simp [Walk.length_cons]
  obtain ⟨b₀, d₀, h_first, mid₀, h_last, hw₀_eq⟩ := walk_cons_snoc w₀ hw₀_ge2
  have h_first_last : b₀ ≠ d₀ := by
    intro hbd
    subst hbd
    have hlen : mid₀.length + 2 = w₀.length := by
      rw [hw₀_eq]
      simp [Walk.length_append]
    have hodd' : mid₀.length % 2 = 1 := by omega
    have hle := hmin mid₀ hodd'
    omega
  have h_alt : ∀ {c d : V} (mid : H.Walk c d) {a : V} (pre : H.Walk x₀ a)
      (h₁ : H.Adj a c) (h₂ : H.Adj d x₀),
      w₀ = pre.append (Walk.cons h₁ (mid.append (Walk.cons h₂ Walk.nil))) →
      ∀ (t₁ : Bool), (if t₁ then M₁.Adj a c else M₂.Adj a c) →
        let t₂ := xor t₁ (mid.length % 2 == 0)
        (if t₂ then M₁.Adj d x₀ else M₂.Adj d x₀) := by
    intro c d mid
    induction mid with
    | nil =>
      intro a pre h₁ h₂ heq t₁ ht₁
      have hne : a ≠ x₀ := h_no_bt_mid pre h₁ h₂ Walk.nil heq
      cases t₁
      · simp only [Bool.false_eq_true, ↓reduceIte, Walk.length_nil, Nat.zero_mod,
          beq_self_eq_true, Bool.false_xor] at ht₁ ⊢
        rcases h₂ with hm1 | hm2
        · exact hm1
        · exact absurd (hM₂ _ a x₀ (SimpleGraph.Adj.symm ht₁) hm2) hne
      · simp only [↓reduceIte, Walk.length_nil, Nat.zero_mod, beq_self_eq_true,
          Bool.true_xor] at ht₁ ⊢
        rcases h₂ with hm1 | hm2
        · exact absurd (hM₁ _ a x₀ (SimpleGraph.Adj.symm ht₁) hm1) hne
        · exact hm2
    | @cons c c' d hm rest ih =>
      intro a pre h₁ h₂ heq t₁ ht₁
      have hne : a ≠ c' := h_no_bt_mid pre h₁ hm (rest.append (Walk.cons h₂ Walk.nil)) heq
      have htm : if !t₁ then M₁.Adj c c' else M₂.Adj c c' := by
        cases t₁
        · simp only [Bool.not_false, ↓reduceIte] at ht₁ ⊢
          rcases hm with hm1 | hm2
          · exact hm1
          · exact absurd (hM₂ c a c' (SimpleGraph.Adj.symm ht₁) hm2) hne
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht₁ ⊢
          rcases hm with hm1 | hm2
          · exact absurd (hM₁ c a c' (SimpleGraph.Adj.symm ht₁) hm1) hne
          · exact hm2
      have heq' : w₀ = (pre.append (Walk.cons h₁ Walk.nil)).append
          (Walk.cons hm (rest.append (Walk.cons h₂ Walk.nil))) := by
        rw [heq]
        exact walk_append_cons_nil pre h₁ (Walk.cons hm (rest.append (Walk.cons h₂ Walk.nil)))
      have h_ih := ih (pre.append (Walk.cons h₁ Walk.nil)) hm h₂ heq' (!t₁) htm
      have h_xor : xor (!t₁) (rest.length % 2 == 0) = xor t₁ ((Walk.cons hm rest).length % 2 == 0) := by
        simp only [Walk.length_cons]
        rcases Nat.mod_two_eq_zero_or_one rest.length with hmod | hmod <;>
          cases t₁ <;> simp [Nat.add_mod, hmod]
      rwa [← h_xor]
  have hmid_odd : mid₀.length % 2 = 1 := by
    have hlen : w₀.length = mid₀.length + 2 := by
      rw [hw₀_eq]
      simp [Walk.length_append]
    omega
  have h_even_false : (mid₀.length % 2 == 0) = false := by
    rw [hmid_odd]
    rfl
  have h_first' := h_first
  rcases h_first' with hm1 | hm2
  · have h_last_m1 := h_alt mid₀ Walk.nil h_first h_last hw₀_eq true hm1
    simp only [h_even_false, Bool.true_xor] at h_last_m1
    exact h_first_last (hM₁ x₀ b₀ d₀ hm1 (SimpleGraph.Adj.symm h_last_m1))
  · have h_last_m2 := h_alt mid₀ Walk.nil h_first h_last hw₀_eq false hm2
    simp only [h_even_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte] at h_last_m2
    exact h_first_last (hM₂ x₀ b₀ d₀ hm2 (SimpleGraph.Adj.symm h_last_m2))

/-- Aharoni–Alon–Haxell theorem for `Δ = 1`: every graph of max degree `1` is strongly `2`-colorable. -/
lemma maxDegree_one_strongly_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree = 1) :
    IsStronglyColorable G 2 := by
  intro part hpart
  have hM₁ : ∀ x y z, G.Adj x y → G.Adj x z → y = z := by
    intro x y z hxy hxz
    have hle : (G.neighborFinset x).card ≤ 1 := by
      rw [G.card_neighborFinset_eq_degree]
      have := G.degree_le_maxDegree x
      omega
    have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    have hz : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hxz
    exact Finset.card_le_one.mp hle y hy z hz
  let M₂ : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ part u = part v
      symm := ⟨fun _ _ ⟨hne, hp⟩ => ⟨hne.symm, hp.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hM₂ : ∀ x y z, M₂.Adj x y → M₂.Adj x z → y = z := by
    intro x y z ⟨hxy, hpxy⟩ ⟨hxz, hpxz⟩
    by_contra hyz
    let S := Finset.univ.filter (fun v => part v = part x)
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpxy.symm⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hpxz.symm⟩
    have h3 : ({x, y, z} : Finset V).card ≤ S.card := by
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hcard3 : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
      simp [hxy, hxz]
    have hS2 := hpart (part x)
    dsimp only [S] at h3
    omega
  let H := G ⊔ M₂
  have h_no_odd := no_odd_closed_walk_of_two_matchings G M₂ hM₁ hM₂
  let r : V → V := fun v => Classical.choose (H.connectedComponentMk v).exists_rep
  let c : V → Fin 2 := fun v => ⟨H.dist (r v) v % 2, Nat.mod_lt _ (by decide)⟩
  have hc_adj : ∀ u v, H.Adj u v → c u ≠ c v := by
    intro u v huv heq
    have hr_eq : r u = r v := by
      have hcc : H.connectedComponentMk u = H.connectedComponentMk v :=
        ConnectedComponent.eq.mpr (Adj.reachable huv)
      simp only [r, hcc]
    have hru : H.Reachable (r u) u :=
      ConnectedComponent.eq.mp (Classical.choose_spec (H.connectedComponentMk u).exists_rep)
    have hrv : H.Reachable (r u) v := hru.trans (Adj.reachable huv)
    obtain ⟨p, hp⟩ := exists_walk_dist H hru
    obtain ⟨q, hq⟩ := exists_walk_dist H hrv
    let w : H.Walk (r u) (r u) := p.append (Walk.cons huv q.reverse)
    have hmod : H.dist (r u) u % 2 = H.dist (r v) v % 2 := by
      simpa [c] using congrArg Fin.val heq
    rw [← hr_eq] at hmod
    have hlen : w.length = H.dist (r u) u + 1 + H.dist (r u) v := by
      simp [w, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp, hq]
      omega
    have hodd : w.length % 2 = 1 := by
      rw [hlen]
      omega
    exact h_no_odd ⟨r u, w, hodd⟩
  refine ⟨c, ?_, ?_⟩
  · intro u v huv
    exact hc_adj u v (Or.inl huv)
  · intro u v hp hne
    exact hc_adj u v (Or.inr ⟨hne, hp⟩)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ G.maxDegree → 2 * G.maxDegree < Fintype.card V → G.Connected →
    IsStronglyColorable G (2 * G.maxDegree)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ G.maxDegree → 2 * G.maxDegree < Fintype.card V → ¬ G.Connected →
    IsStronglyColorable G (2 * G.maxDegree)

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_colorability.main := by
  intro h1 h2 V _ _ G _ hdeg
  rcases eq_or_lt_of_le hdeg with hdeg1 | hdeg2
  · rw [← hdeg1, mul_one]
    exact maxDegree_one_strongly_colorable G hdeg1.symm
  · by_cases hcard : Fintype.card V ≤ 2 * G.maxDegree
    · exact small_card_strongly_colorable G (2 * G.maxDegree) hcard
    · push Not at hcard
      by_cases hconn : G.Connected
      · exact h1 V G hdeg2 hcard hconn
      · exact h2 V G hdeg2 hcard hconn

end OMA.R_opg_strong_colorability_R1
