import OMAStatements.S_mo_334933
import Mathlib

namespace OMA.P_mo_334933

open MeasureTheory ProbabilityTheory OMA.S_mo_334933

def cor (z d : ℕ) : ℕ := if z = 0 then 0 else (z - 1).choose d

theorem cor_succ (k d : ℕ) : cor (k + 1) (d + 1) = cor k (d + 1) + cor k d := by
  cases k with
  | zero => simp [cor]
  | succ k => simp [cor, Nat.choose_succ_succ, add_comm]

theorem side_true (r : ℝ) : side true r ↔ 0 < r := by simp [side]
theorem side_false (r : ℝ) : side false r ↔ r < 0 := by simp [side]

theorem side_zero (b : Bool) : ¬ side b 0 := by
  cases b
  · rw [side_false]; exact lt_irrefl 0
  · rw [side_true]; exact lt_irrefl 0

theorem side_open (b : Bool) : IsOpen {r : ℝ | side b r} := by
  cases b
  · have : {r : ℝ | side false r} = Set.Iio (0:ℝ) := by ext r; simp [side]
    rw [this]; exact isOpen_Iio
  · have : {r : ℝ | side true r} = Set.Ioi (0:ℝ) := by ext r; simp [side]
    rw [this]; exact isOpen_Ioi

theorem side_comb (b : Bool) {r1 r2 α β : ℝ} (h1 : side b r1) (h2 : side b r2)
    (hα : 0 < α) (hβ : 0 < β) : side b (α * r1 + β * r2) := by
  cases b
  · rw [side_false] at *
    nlinarith [mul_pos hα (neg_pos.2 h1), mul_pos hβ (neg_pos.2 h2)]
  · rw [side_true] at *
    nlinarith [mul_pos hα h1, mul_pos hβ h2]

theorem side_key (b : Bool) (r : ℝ) (hr : r ≠ 0) : side b r ↔ b = decide (0 < r) := by
  cases b
  · rw [side_false]
    constructor
    · intro h; exact (decide_eq_false (not_lt.2 h.le)).symm
    · intro h
      have := of_decide_eq_false h.symm
      exact lt_of_le_of_ne (not_lt.1 this) hr
  · rw [side_true]
    constructor
    · intro h; exact (decide_eq_true h).symm
    · intro h; exact of_decide_eq_true h.symm

def cons {n : ℕ} (b : Bool) (s : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons b s

theorem cons_zero {n : ℕ} (b : Bool) (s : Fin n → Bool) : cons b s 0 = b := by simp [cons]
theorem cons_succ {n : ℕ} (b : Bool) (s : Fin n → Bool) (i : Fin n) :
    cons b s i.succ = s i := by simp [cons]
theorem cons_eta {n : ℕ} (s : Fin (n + 1) → Bool) : cons (s 0) (fun i => s i.succ) = s := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [cons_zero]
  · intro j; rw [cons_succ]
theorem cons_inj {n : ℕ} (b : Bool) : Function.Injective (cons (n := n) b) := by
  intro s t h
  funext i
  have := congrFun h i.succ
  rwa [cons_succ, cons_succ] at this

section count
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Number of realized strict sign patterns. -/
noncomputable def N {n : ℕ} (φ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) : ℕ :=
  Set.ncard {s : Fin n → Bool | ∃ x : E, ∀ i, side (s i) (φ i x - c i)}

theorem perturb {n : ℕ} (φ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) (s : Fin n → Bool) (x v : E)
    (hx : ∀ i, side (s i) (φ i x - c i)) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i, side (s i) (φ i (x + ε • v) - c i)) ∧
      (∀ i, side (s i) (φ i (x - ε • v) - c i)) := by
  have h : ∀ᶠ ε in nhds (0:ℝ), ∀ i, side (s i) ((φ i x - c i) + ε * φ i v) := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun ε : ℝ => (φ i x - c i) + ε * φ i v) 0 := by fun_prop
    have := hc.preimage_mem_nhds ((side_open (s i)).mem_nhds (by simpa using hx i))
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hd2 : 0 < δ / 2 := by positivity
  refine ⟨δ / 2, hd2, fun i => ?_, fun i => ?_⟩
  · have h1 := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hd2]; linarith) i
    have e : φ i (x + (δ / 2) • v) - c i = (φ i x - c i) + (δ / 2) * φ i v := by
      rw [map_add, map_smul, smul_eq_mul]; ring
    rw [e]; exact h1
  · have h1 := hball (y := -(δ / 2))
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hd2]; linarith) i
    have e : φ i (x - (δ / 2) • v) - c i = (φ i x - c i) + (-(δ / 2)) * φ i v := by
      rw [map_sub, map_smul, smul_eq_mul]; ring
    rw [e]; exact h1

theorem cross {n : ℕ} (φ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) (s : Fin n → Bool)
    (ψ : E →ₗ[ℝ] ℝ) (γ : ℝ) (x y : E)
    (hx : ∀ i, side (s i) (φ i x - c i)) (hy : ∀ i, side (s i) (φ i y - c i))
    (h0x : 0 < ψ x - γ) (h0y : ψ y - γ < 0) :
    ∃ z : E, ψ z - γ = 0 ∧ ∀ i, side (s i) (φ i z - c i) := by
  have hD : 0 < ψ x - ψ y := by linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = -(ψ y - γ) / (ψ x - ψ y) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (ψ x - γ) / (ψ x - ψ y) := ⟨_, rfl⟩
  have hαpos : 0 < α := by rw [hα]; exact div_pos (by linarith) hD
  have hβpos : 0 < β := by rw [hβ]; exact div_pos h0x hD
  have hsum : α + β = 1 := by
    rw [hα, hβ, ← add_div, div_eq_one_iff_eq hD.ne']; ring
  have aff : ∀ (χ : E →ₗ[ℝ] ℝ) (κ : ℝ),
      χ (α • x + β • y) - κ = α * (χ x - κ) + β * (χ y - κ) := by
    intro χ κ
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination κ * hsum
  refine ⟨α • x + β • y, ?_, fun i => ?_⟩
  · rw [aff, hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
    left; ring
  · rw [aff]; exact side_comb _ (hx i) (hy i) hαpos hβpos

theorem count_step {n : ℕ} (φ : Fin (n + 1) → E →ₗ[ℝ] ℝ) (c : Fin (n + 1) → ℝ)
    (v : E) (hv : φ 0 v = 1) (p : E) (hp : φ 0 p = c 0) :
    N φ c = N (fun i : Fin n => φ i.succ) (fun i : Fin n => c i.succ) +
      N (fun i : Fin n => (φ i.succ).comp (LinearMap.ker (φ 0)).subtype)
        (fun i : Fin n => c i.succ - φ i.succ p) := by
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → Bool) → E → Prop,
      P = fun s x => ∀ i : Fin n, side (s i) (φ i.succ x - c i.succ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Set (Fin n → Bool), T = {s | ∃ x, 0 < φ 0 x - c 0 ∧ P s x} := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Set (Fin n → Bool), F = {s | ∃ x, φ 0 x - c 0 < 0 ∧ P s x} := ⟨_, rfl⟩
  have hR : {s : Fin (n + 1) → Bool | ∃ x : E, ∀ i, side (s i) (φ i x - c i)} =
      cons true '' T ∪ cons false '' F := by
    ext s
    constructor
    · rintro ⟨x, hx⟩
      rw [Fin.forall_fin_succ] at hx
      cases h : s 0
      · right
        refine ⟨fun i => s i.succ, ?_, by rw [← h]; exact cons_eta s⟩
        rw [hF]
        refine ⟨x, ?_, ?_⟩
        · have := hx.1; rw [h, side_false] at this; exact this
        · rw [hP]; exact hx.2
      · left
        refine ⟨fun i => s i.succ, ?_, by rw [← h]; exact cons_eta s⟩
        rw [hT]
        refine ⟨x, ?_, ?_⟩
        · have := hx.1; rw [h, side_true] at this; exact this
        · rw [hP]; exact hx.2
    · rintro (⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩)
      · rw [hT] at hs'
        obtain ⟨x, h0, hPx⟩ := hs'
        rw [hP] at hPx
        refine ⟨x, Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩⟩
        · rw [cons_zero, side_true]; exact h0
        · rw [cons_succ]; exact hPx i
      · rw [hF] at hs'
        obtain ⟨x, h0, hPx⟩ := hs'
        rw [hP] at hPx
        refine ⟨x, Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩⟩
        · rw [cons_zero, side_false]; exact h0
        · rw [cons_succ]; exact hPx i
  have hdisj : Disjoint (cons true '' T) (cons false '' F) := by
    rw [Set.disjoint_left]
    rintro s ⟨a, _, rfl⟩ ⟨b, _, hb⟩
    have := congrFun hb 0
    rw [cons_zero, cons_zero] at this
    exact Bool.noConfusion this
  have hU : T ∪ F = {s : Fin n → Bool | ∃ x : E, ∀ i, side (s i) (φ i.succ x - c i.succ)} := by
    ext s
    rw [hT, hF, hP]
    constructor
    · rintro (⟨x, _, h⟩ | ⟨x, _, h⟩) <;> exact ⟨x, h⟩
    · rintro ⟨x, h⟩
      rcases lt_trichotomy (φ 0 x - c 0) 0 with h0 | h0 | h0
      · right; exact ⟨x, h0, h⟩
      · obtain ⟨ε, hε, h1, _⟩ := perturb (fun i : Fin n => φ i.succ) (fun i => c i.succ) s x v h
        left
        refine ⟨x + ε • v, ?_, h1⟩
        rw [map_add, map_smul, hv, smul_eq_mul, mul_one]; linarith
      · left; exact ⟨x, h0, h⟩
  have hI : T ∩ F = {s : Fin n → Bool | ∃ w : LinearMap.ker (φ 0), ∀ i,
      side (s i) ((φ i.succ).comp (LinearMap.ker (φ 0)).subtype w - (c i.succ - φ i.succ p))} := by
    ext s
    rw [hT, hF, hP]
    constructor
    · rintro ⟨⟨x, hx0, hx⟩, ⟨y, hy0, hy⟩⟩
      obtain ⟨z, hz0, hz⟩ := cross (fun i : Fin n => φ i.succ) (fun i => c i.succ) s (φ 0) (c 0)
        x y hx hy hx0 hy0
      refine ⟨⟨z - p, ?_⟩, fun i => ?_⟩
      · rw [LinearMap.mem_ker, map_sub]; linarith
      · have e : (φ i.succ).comp (LinearMap.ker (φ 0)).subtype ⟨z - p, by
            rw [LinearMap.mem_ker, map_sub]; linarith⟩ - (c i.succ - φ i.succ p)
            = φ i.succ z - c i.succ := by
          show φ i.succ (z - p) - (c i.succ - φ i.succ p) = φ i.succ z - c i.succ
          rw [map_sub]; ring
        rw [e]; exact hz i
    · rintro ⟨w, hw⟩
      have hw0 : φ 0 (w : E) = 0 := LinearMap.mem_ker.1 w.2
      have hx : ∀ i : Fin n, side (s i) (φ i.succ (p + (w : E)) - c i.succ) := by
        intro i
        have e : φ i.succ (p + (w : E)) - c i.succ =
            (φ i.succ).comp (LinearMap.ker (φ 0)).subtype w - (c i.succ - φ i.succ p) := by
          show _ = φ i.succ (w : E) - (c i.succ - φ i.succ p)
          rw [map_add]; ring
        rw [e]; exact hw i
      have hx0 : φ 0 (p + (w : E)) - c 0 = 0 := by rw [map_add, hw0]; linarith
      obtain ⟨ε, hε, h1, h2⟩ := perturb (fun i : Fin n => φ i.succ) (fun i => c i.succ) s
        (p + (w : E)) v hx
      refine ⟨⟨_, ?_, h1⟩, ⟨_, ?_, h2⟩⟩
      · rw [map_add, map_smul, hv, smul_eq_mul, mul_one]; linarith
      · rw [map_sub, map_smul, hv, smul_eq_mul, mul_one]; linarith
  have h3 := Set.ncard_union_add_ncard_inter T F
  rw [hU, hI] at h3
  unfold N
  rw [hR, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ (cons_inj true),
    Set.ncard_image_of_injective _ (cons_inj false)]
  exact h3.symm

def CA {n : ℕ} (d : ℕ) (φ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ d → ∀ t : Fin n → ℝ, ∃ x : E, ∀ i ∈ S, φ i x - c i = t i

def CB {n : ℕ} (d : ℕ) (φ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) (Z : Fin n → Prop) : Prop :=
  ∀ S : Finset (Fin n), S.card = d + 1 → (∃ i ∈ S, ¬ Z i) →
    ¬ ∃ x : E, ∀ i ∈ S, φ i x - c i = 0

def CC {n : ℕ} (φ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) (Z : Fin n → Prop) : Prop :=
  ∃ p : E, ∀ i, Z i → φ i p - c i = 0

end count

open Classical in
theorem count_zero (n : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 0) (φ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) (Z : Fin n → Prop)
    (hB : CB 0 φ c Z) (hC : CC φ c Z) :
    N φ c + cor (Finset.univ.filter Z).card 0 = 1 := by
  have hsub : Subsingleton E := Module.finrank_zero_iff.1 hd
  obtain ⟨p, hp⟩ := hC
  by_cases hZ : ∃ i, Z i
  · obtain ⟨i, hi⟩ := hZ
    have hne : (Finset.univ.filter Z).card ≠ 0 :=
      Finset.card_ne_zero.2 ⟨i, by simp [hi]⟩
    have h0 : N φ c = 0 := by
      unfold N
      have : {s : Fin n → Bool | ∃ x : E, ∀ i, side (s i) (φ i x - c i)} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro s ⟨x, h⟩
        have h1 := h i
        have e : φ i x - c i = 0 := by rw [Subsingleton.elim x p]; exact hp i hi
        rw [e] at h1
        exact side_zero _ h1
      rw [this, Set.ncard_empty]
    rw [h0]
    simp [cor, hne]
  · have hZ' : ∀ i, ¬ Z i := fun i hi => hZ ⟨i, hi⟩
    have hcard : (Finset.univ.filter Z).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact hZ' i
    have hr : ∀ i, φ i 0 - c i ≠ 0 := by
      intro i h0
      apply hB {i} (by simp) ⟨i, by simp, hZ' i⟩
      exact ⟨0, fun j hj => by rw [Finset.mem_singleton.1 hj]; exact h0⟩
    have h1 : N φ c = 1 := by
      unfold N
      have : {s : Fin n → Bool | ∃ x : E, ∀ i, side (s i) (φ i x - c i)} =
          {fun i => decide (0 < φ i 0 - c i)} := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, h⟩
          funext i
          have := h i
          rw [Subsingleton.elim x 0] at this
          exact (side_key _ _ (hr i)).1 this
        · rintro rfl
          exact ⟨0, fun i => (side_key _ _ (hr i)).2 rfl⟩
      rw [this, Set.ncard_singleton]
    rw [h1, hcard]
    simp [cor]

open Classical in
theorem count (n : ℕ) : ∀ (d : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E = d →
    ∀ (φ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ) (Z : Fin n → Prop),
    CA d φ c → CB d φ c Z → CC φ c Z →
    N φ c + cor (Finset.univ.filter Z).card d = ∑ j ∈ Finset.range (d + 1), n.choose j := by
  induction n with
  | zero =>
    intro d E _ _ _ hd φ c Z hA hB hC
    have h1 : N φ c = 1 := by
      unfold N
      have : {s : Fin 0 → Bool | ∃ x : E, ∀ i, side (s i) (φ i x - c i)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨0, fun i => i.elim0⟩
      rw [this, Set.ncard_univ]
      simp
    rw [h1]
    simp [cor, Finset.sum_range_succ']
  | succ n ih =>
    intro d E _ _ _ hd φ c Z hA hB hC
    cases d with
    | zero =>
      rw [count_zero (n + 1) E hd φ c Z hB hC]
      simp
    | succ d =>
      obtain ⟨x1, h1⟩ := hA {0} (by simp) (fun _ => 1)
      obtain ⟨x0, h0⟩ := hA {0} (by simp) (fun _ => 0)
      have h1' := h1 0 (by simp)
      have h0' := h0 0 (by simp)
      have hv : φ 0 (x1 - x0) = 1 := by rw [map_sub]; linarith
      obtain ⟨q, hq⟩ := hC
      obtain ⟨p, hp0, hpZ⟩ : ∃ p : E, φ 0 p - c 0 = 0 ∧ (Z 0 → ∀ i, Z i → φ i p - c i = 0) := by
        by_cases hZ0 : Z 0
        · exact ⟨q, hq 0 hZ0, fun _ => hq⟩
        · exact ⟨x0, h0', fun h => absurd h hZ0⟩
      have hne : φ 0 ≠ 0 := by
        intro h; rw [h] at hv; simp at hv
      have hK : Module.finrank ℝ (LinearMap.ker (φ 0)) = d := by
        have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := φ 0) hne
        omega
      have hnot : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by
        intro S h
        obtain ⟨k, _, hk⟩ := Finset.mem_map.1 h
        exact Fin.succ_ne_zero k hk
      have hmem : ∀ (S : Finset (Fin n)) (i : Fin n), i ∈ S → i.succ ∈ S.map (Fin.succEmb n) :=
        fun S i hi => Finset.mem_map.2 ⟨i, hi, rfl⟩
      have hAD : CA (d + 1) (fun i : Fin n => φ i.succ) (fun i : Fin n => c i.succ) := by
        intro S hS t
        obtain ⟨x, hx⟩ := hA (S.map (Fin.succEmb n)) (by rwa [Finset.card_map])
          (Fin.cons 0 t : Fin (n + 1) → ℝ)
        refine ⟨x, fun i hi => ?_⟩
        have := hx i.succ (hmem S i hi)
        simpa using this
      have hBD : CB (d + 1) (fun i : Fin n => φ i.succ) (fun i : Fin n => c i.succ)
          (fun i : Fin n => Z i.succ) := by
        rintro S hS ⟨i, hi, hZi⟩ ⟨x, hx⟩
        refine hB (S.map (Fin.succEmb n)) (by rwa [Finset.card_map]) ⟨i.succ, hmem S i hi, hZi⟩
          ⟨x, fun j hj => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
        exact hx k hk
      have hAR : CA d (fun i : Fin n => (φ i.succ).comp (LinearMap.ker (φ 0)).subtype)
          (fun i : Fin n => c i.succ - φ i.succ p) := by
        intro S hS t
        obtain ⟨x, hx⟩ := hA (insert 0 (S.map (Fin.succEmb n)))
          ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map]; omega))
          (Fin.cons 0 t : Fin (n + 1) → ℝ)
        have hx0 := hx 0 (Finset.mem_insert_self _ _)
        simp only [Fin.cons_zero] at hx0
        have hmk : x - p ∈ LinearMap.ker (φ 0) := by
          rw [LinearMap.mem_ker, map_sub]; linarith
        refine ⟨⟨x - p, hmk⟩, fun i hi => ?_⟩
        have h2 := hx i.succ (Finset.mem_insert_of_mem (hmem S i hi))
        simp only [Fin.cons_succ] at h2
        show φ i.succ (x - p) - (c i.succ - φ i.succ p) = t i
        rw [map_sub]; linarith
      have hBR : CB d (fun i : Fin n => (φ i.succ).comp (LinearMap.ker (φ 0)).subtype)
          (fun i : Fin n => c i.succ - φ i.succ p) (fun i : Fin n => Z 0 ∧ Z i.succ) := by
        rintro S hS ⟨i, hi, hZi⟩ ⟨w, hw⟩
        have hw0 : φ 0 (w : E) = 0 := LinearMap.mem_ker.1 w.2
        refine hB (insert 0 (S.map (Fin.succEmb n)))
          (by rw [Finset.card_insert_of_notMem (hnot S), Finset.card_map, hS]) ?_
          ⟨p + (w : E), fun j hj => ?_⟩
        · by_cases hZ0 : Z 0
          · exact ⟨i.succ, Finset.mem_insert_of_mem (hmem S i hi), fun h => hZi ⟨hZ0, h⟩⟩
          · exact ⟨0, Finset.mem_insert_self _ _, hZ0⟩
        · rcases Finset.mem_insert.1 hj with rfl | hj
          · rw [map_add, hw0]; linarith
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
            have h3 : φ k.succ (w : E) - (c k.succ - φ k.succ p) = 0 := hw k hk
            show φ k.succ (p + (w : E)) - c k.succ = 0
            rw [map_add]; linarith
      have hCR : CC (fun i : Fin n => (φ i.succ).comp (LinearMap.ker (φ 0)).subtype)
          (fun i : Fin n => c i.succ - φ i.succ p) (fun i : Fin n => Z 0 ∧ Z i.succ) := by
        refine ⟨0, fun i hi => ?_⟩
        have := hpZ hi.1 i.succ hi.2
        show φ i.succ ((0 : LinearMap.ker (φ 0)) : E) - (c i.succ - φ i.succ p) = 0
        rw [show (((0 : LinearMap.ker (φ 0)) : E)) = 0 from rfl, map_zero]; linarith
      have ihD := ih (d + 1) E hd (fun i : Fin n => φ i.succ) (fun i : Fin n => c i.succ)
        (fun i : Fin n => Z i.succ) hAD hBD ⟨q, fun i => hq i.succ⟩
      have hstep := count_step φ c (x1 - x0) hv p (by linarith)
      have hcardZ := Fin.card_filter_univ_succ Z
      have hsum : ∑ j ∈ Finset.range (d + 1 + 1), (n + 1).choose j =
          ∑ j ∈ Finset.range (d + 1 + 1), n.choose j + ∑ j ∈ Finset.range (d + 1), n.choose j := by
        rw [Finset.sum_range_succ' (fun j => (n + 1).choose j) (d + 1)]
        have h2 := Finset.sum_range_succ' (fun j => n.choose j) (d + 1)
        simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right] at h2 ⊢
        omega
      rw [hsum, hstep, hcardZ]
      by_cases hZ0 : Z 0
      · have hBR' : CB d (fun i : Fin n => (φ i.succ).comp (LinearMap.ker (φ 0)).subtype)
            (fun i : Fin n => c i.succ - φ i.succ p) (fun i : Fin n => Z i.succ) := by
          rintro S hS ⟨i, hi, hZi⟩
          exact hBR S hS ⟨i, hi, fun h => hZi h.2⟩
        have hCR' : CC (fun i : Fin n => (φ i.succ).comp (LinearMap.ker (φ 0)).subtype)
            (fun i : Fin n => c i.succ - φ i.succ p) (fun i : Fin n => Z i.succ) := by
          obtain ⟨w, hw⟩ := hCR
          exact ⟨w, fun i hi => hw i ⟨hZ0, hi⟩⟩
        have ihR := ih d (LinearMap.ker (φ 0)) hK _ _ _ hAR hBR' hCR'
        rw [if_pos hZ0, cor_succ]
        omega
      · have hBR' : CB d (fun i : Fin n => (φ i.succ).comp (LinearMap.ker (φ 0)).subtype)
            (fun i : Fin n => c i.succ - φ i.succ p) (fun _ : Fin n => False) := by
          rintro S hS ⟨i, hi, _⟩
          exact hBR S hS ⟨i, hi, fun h => hZ0 h.1⟩
        have hCR' : CC (fun i : Fin n => (φ i.succ).comp (LinearMap.ker (φ 0)).subtype)
            (fun i : Fin n => c i.succ - φ i.succ p) (fun _ : Fin n => False) :=
          ⟨0, fun i hi => hi.elim⟩
        have ihR := ih d (LinearMap.ker (φ 0)) hK _ _ _ hAR hBR' hCR'
        have e2 : ∀ (inst : DecidablePred fun _ : Fin n => False),
            cor (@Finset.filter _ (fun _ => False) inst Finset.univ).card d = 0 := by
          intro inst; simp [cor]
        rw [e2] at ihR
        rw [if_neg hZ0]
        omega

/-- The linear functional given by a row. -/
def rowFun {n m : ℕ} (W : Mat n m) (i : Fin n) : V m →ₗ[ℝ] ℝ where
  toFun := fun x => dotProduct (W i) x
  map_add' := by intro x y; simp [dotProduct_add]
  map_smul' := by intro r x; simp [dotProduct_smul]

def Good {n m : ℕ} (W : Mat n m) (b : V n) : Prop :=
  CA m (rowFun W) b ∧ CB m (rowFun W) b (fun i => b i = 0)

/-- The closed form. -/
noncomputable def val (n m : ℕ) (b : V n) : ℝ :=
  (∑ j ∈ Finset.range (m+1), (n.choose j : ℝ)) -
    (if zeros b = 0 then 0 else ((zeros b - 1).choose m : ℝ))

theorem regions_eq {n m : ℕ} (W : Mat n m) (b : V n) : regions W b = (N (rowFun W) b : ℝ) := by
  classical
  unfold regions N
  rw [Finset.sum_boole, ← Set.ncard_coe_finset]
  congr 2
  ext s
  rw [Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem count_gen {n m : ℕ} (W : Mat n m) (b : V n) (h : Good W b) :
    regions W b = val n m b := by
  classical
  have hc := count n m (V m) (by simp) (rowFun W) b (fun i => b i = 0) h.1 h.2
    ⟨0, fun i hi => by simp [rowFun, hi]⟩
  have hz : (Finset.univ.filter fun i : Fin n => b i = 0).card = zeros b := by
    unfold zeros
    rw [Finset.card_filter]
  rw [hz] at hc
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  rw [regions_eq, val]
  push_cast [cor] at hc'
  linarith

open Module in
theorem dot_of_fun {m : ℕ} (g : V m →ₗ[ℝ] ℝ) : ∃ x : V m, ∀ w, g w = dotProduct w x :=
  ⟨fun k => g (fun j => if k = j then 1 else 0), fun w => by
    rw [LinearMap.pi_apply_eq_sum_univ g w]; rfl⟩

def dotL {m : ℕ} (x : V m) : V m →ₗ[ℝ] ℝ where
  toFun := fun w => dotProduct w x
  map_add' := by intro a b; simp [add_dotProduct]
  map_smul' := by intro r a; simp [smul_dotProduct]

theorem pi_null {α : Type} [MeasurableSpace α] {k : ℕ} (ν : Measure α) [SigmaFinite ν]
    (i : Fin (k + 1)) (B : Set (Fin (k + 1) → α)) (hB : MeasurableSet B)
    (h : ∀ W : Fin (k + 1) → α, ν {w | Function.update W i w ∈ B} = 0) :
    Measure.pi (fun _ : Fin (k + 1) => ν) B = 0 := by
  have key : ∀ e : (Fin (k + 1) → α) ≃ᵐ α × (Fin k → α),
      MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) => ν))
        (ν.prod (Measure.pi (fun _ : Fin k => ν))) →
      (∀ w y, e.symm (w, y) = i.insertNth w y) →
      Measure.pi (fun _ : Fin (k + 1) => ν) B = 0 := by
    intro e hmp hsymm
    have e1 := hmp.measure_preimage_equiv (e.symm ⁻¹' B)
    have e2 : e ⁻¹' (e.symm ⁻¹' B) = B := by ext W; simp
    rw [e2] at e1
    rw [e1, Measure.prod_apply_symm (e.symm.measurable hB)]
    have h0 : ∀ y : Fin k → α, ν ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' B)) = 0 := by
      intro y
      rcases isEmpty_or_nonempty α with hα | hα
      · rw [Set.eq_empty_of_isEmpty ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' B))]; exact measure_empty
      · obtain ⟨w'⟩ := hα
        have h1 := h (i.insertNth w' y)
        have h2 : ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' B)) =
            {w | Function.update (i.insertNth w' y : Fin (k + 1) → α) i w ∈ B} := by
          ext w
          show e.symm (w, y) ∈ B ↔ Function.update (i.insertNth w' y : Fin (k + 1) → α) i w ∈ B
          rw [hsymm, Fin.update_insertNth]
        rw [h2]; exact h1
    simp [h0]
  exact key (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) i)
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i) (fun w y => rfl)

theorem row_null (m : ℕ) (x0 : V m) (hx0 : x0 ≠ 0) (β : ℝ) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 1) {w : V m | dotProduct w x0 = β} = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, x0 j ≠ 0 := by
    by_contra hne; exact hx0 (funext fun j => by_contra fun h => hne ⟨j, h⟩)
  rcases m with _ | m
  · exact j.elim0
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine pi_null (gaussianReal 0 1) j _ ?_ (fun W => ?_)
  · exact (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const).measurableSet
  · apply Set.Subsingleton.measure_zero
    intro t1 ht1 t2 ht2
    have key : ∀ t : ℝ, dotProduct (Function.update W j t) x0 =
        dotProduct (Function.update W j 0) x0 + t * x0 j := by
      intro t
      have : Function.update W j t = Function.update W j 0 + Pi.single j t := by
        ext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      rw [this, add_dotProduct, single_dotProduct]
    have h1 : dotProduct (Function.update W j t1) x0 = β := ht1
    have h2 : dotProduct (Function.update W j t2) x0 = β := ht2
    rw [key] at h1 h2
    exact mul_right_cancel₀ hj (by linarith)

theorem aug_null (m : ℕ) (U : Submodule ℝ (V m × ℝ)) (hU : U ≠ ⊤) (β : ℝ) (hβ : β ≠ 0) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 1) {w : V m | ((w, β) : V m × ℝ) ∈ U} = 0 := by
  obtain ⟨L, hL0, hUL⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hU)
  obtain ⟨x0, hx0⟩ := dot_of_fun (L.comp (LinearMap.inl ℝ (V m) ℝ))
  have hdec : ∀ (u : V m) (γ : ℝ), L (u, γ) = dotProduct u x0 + γ * L (0, 1) := by
    intro u γ
    have e1 : ((u, γ) : V m × ℝ) = (u, 0) + γ • ((0 : V m), (1 : ℝ)) := by simp
    have e2 : L (u, 0) = dotProduct u x0 := hx0 u
    rw [e1, map_add, map_smul, e2, smul_eq_mul]
  by_cases hx : x0 = 0
  · have : {w : V m | ((w, β) : V m × ℝ) ∈ U} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      have h1 : L (w, β) = 0 := LinearMap.mem_ker.1 (hUL hw)
      rw [hdec, hx, dotProduct_zero, zero_add] at h1
      have h2 : L (0, 1) = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd h hβ
        · exact h
      apply hL0
      apply LinearMap.ext
      rintro ⟨u, γ⟩
      rw [hdec, hx, h2]; simp
    rw [this]; exact measure_empty
  · refine measure_mono_null ?_ (row_null m x0 hx (-(β * L (0, 1))))
    intro w hw
    have h1 : L (w, β) = 0 := LinearMap.mem_ker.1 (hUL hw)
    rw [hdec] at h1
    show dotProduct w x0 = _
    linarith

theorem sub_null (m : ℕ) (U : Submodule ℝ (V m)) (hU : U ≠ ⊤) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 1) {w : V m | w ∈ U} = 0 := by
  have hne : U.prod (⊤ : Submodule ℝ ℝ) ≠ ⊤ := by
    intro htop
    apply hU
    rw [eq_top_iff]
    intro w _
    have : ((w, (0:ℝ)) : V m × ℝ) ∈ U.prod (⊤ : Submodule ℝ ℝ) := by rw [htop]; trivial
    exact (Submodule.mem_prod.1 this).1
  refine measure_mono_null ?_ (aug_null m _ hne 1 one_ne_zero)
  intro w hw
  exact Submodule.mem_prod.2 ⟨hw, Submodule.mem_top⟩

theorem meas_LI {n m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Fin n → V m → F) (hg : ∀ i, Continuous (g i)) (T : Finset (Fin n)) :
    MeasurableSet {W : Mat n m | LinearIndepOn ℝ (fun j => g j (W j)) (T : Set (Fin n))} := by
  have hc : Continuous (fun (W : Mat n m) (x : (T : Set (Fin n))) => g x (W x)) :=
    continuous_pi fun x => (hg x).comp (continuous_apply (x : Fin n))
  exact ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).preimage hc).measurableSet

theorem step {n m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Fin n → V m → F) (hg : ∀ i, Continuous (g i)) (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ S)
    (hnull : ∀ U : Submodule ℝ F, Module.finrank ℝ U ≤ S.card →
      Measure.pi (fun _ : Fin m => gaussianReal 0 1) {w : V m | g i w ∈ U} = 0) :
    ∀ᵐ W ∂law n m, LinearIndepOn ℝ (fun j => g j (W j)) (S : Set (Fin n)) →
      LinearIndepOn ℝ (fun j => g j (W j)) ((insert i S : Finset (Fin n)) : Set (Fin n)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [ae_iff]
  have hm := ((meas_LI g hg S).compl.union (meas_LI g hg (insert i S))).compl
  unfold law
  refine measure_mono_null ?_
    (pi_null (Measure.pi (fun _ : Fin m => gaussianReal 0 1)) i _ hm (fun W => ?_))
  · intro W hW hmem
    rcases hmem with h | h
    · exact hW (fun hS => absurd hS h)
    · exact hW (fun _ => h)
  · refine measure_mono_null ?_
      (hnull (Submodule.span ℝ ((fun j => g j (W j)) '' (S : Set (Fin (k + 1))))) ?_)
    · intro w hw
      have hw' := hw
      rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or] at hw'
      obtain ⟨h1, h2⟩ := hw'
      have h1' : LinearIndepOn ℝ (fun j => g j (Function.update W i w j))
          (S : Set (Fin (k + 1))) := not_not.1 h1
      have h2' : ¬ LinearIndepOn ℝ (fun j => g j (Function.update W i w j))
          ((insert i S : Finset (Fin (k + 1))) : Set (Fin (k + 1))) := h2
      rw [Finset.coe_insert, linearIndepOn_insert (fun h => hi (Finset.mem_coe.1 h))] at h2'
      have h3 : g i (Function.update W i w i) ∈ Submodule.span ℝ
          ((fun j => g j (Function.update W i w j)) '' (S : Set (Fin (k + 1)))) := by
        by_contra hc; exact h2' ⟨h1', hc⟩
      rw [Function.update_self] at h3
      have himg : (fun j => g j (Function.update W i w j)) '' (S : Set (Fin (k + 1))) =
          (fun j => g j (W j)) '' (S : Set (Fin (k + 1))) := by
        apply Set.image_congr
        intro j hj
        have hne : j ≠ i := fun h => hi (h ▸ (Finset.mem_coe.1 hj))
        show g j (Function.update W i w j) = g j (W j)
        rw [Function.update_of_ne hne]
      rw [himg] at h3
      exact h3
    · have := finrank_span_finset_le_card (R := ℝ) (S.image fun j => g j (W j))
      rw [Finset.coe_image] at this
      exact this.trans Finset.card_image_le

theorem ae_rows (n m : ℕ) (S : Finset (Fin n)) : S.card ≤ m →
    ∀ᵐ W ∂law n m, LinearIndepOn ℝ W (S : Set (Fin n)) := by
  induction S using Finset.induction_on with
  | empty => intro _; exact Filter.Eventually.of_forall fun W => by simp
  | insert i S hi ih =>
    intro hc
    rw [Finset.card_insert_of_notMem hi] at hc
    have h1 := ih (by omega)
    have h2 := step (n := n) (m := m) (fun _ w => w) (fun _ => continuous_id) S i hi
      (fun U hU => sub_null m U (by
        intro h; rw [h, finrank_top, Module.finrank_fin_fun] at hU; omega))
    filter_upwards [h1, h2] with W a c
    exact c a

theorem ae_aug (n m : ℕ) (b : V n) (S : Finset (Fin n)) (hS : S.card = m + 1)
    (hb : ∃ i ∈ S, b i ≠ 0) :
    ∀ᵐ W ∂law n m, LinearIndepOn ℝ (fun j => ((W j, b j) : V m × ℝ)) (S : Set (Fin n)) := by
  obtain ⟨i, hi, hbi⟩ := hb
  have hc : (S.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hS]; rfl
  have h1 := ae_rows n m (S.erase i) (by omega)
  have h2 := step (n := n) (m := m) (fun j w => ((w, b j) : V m × ℝ)) (fun j => by fun_prop)
    (S.erase i) i (Finset.notMem_erase i S) (fun U hU => aug_null m U (by
      intro h
      rw [h, finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at hU
      omega) (b i) hbi)
  filter_upwards [h1, h2] with W a c
  rw [← Finset.insert_erase hi]
  apply c
  exact LinearIndepOn.of_comp (LinearMap.fst ℝ (V m) ℝ) a

open Module in
theorem surj_of_LI {n m : ℕ} (W : Mat n m) (S : Finset (Fin n))
    (h : LinearIndepOn ℝ W (S : Set (Fin n))) (τ : Fin n → ℝ) :
    ∃ x : V m, ∀ i ∈ S, dotProduct (W i) x = τ i := by
  have hv : LinearIndependent ℝ (fun i : (S : Set (Fin n)) => W i) := h
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((Basis.span hv).constr ℝ (fun i : (S : Set (Fin n)) => τ i))
  obtain ⟨x, hx⟩ := dot_of_fun g
  refine ⟨x, fun i hi => ?_⟩
  rw [← hx]
  have e : (Basis.span hv ⟨i, Finset.mem_coe.2 hi⟩ : V m) = W i := by rw [Basis.span_apply]
  have h3 := (Basis.span hv).constr_basis ℝ (fun i : (S : Set (Fin n)) => τ i)
    ⟨i, Finset.mem_coe.2 hi⟩
  rw [← hg] at h3
  rw [← e]; exact h3

theorem good_of {n m : ℕ} (W : Mat n m) (b : V n)
    (h1 : ∀ S : Finset (Fin n), S.card ≤ m → LinearIndepOn ℝ W (S : Set (Fin n)))
    (h2 : ∀ S : Finset (Fin n), S.card = m + 1 → (∃ i ∈ S, b i ≠ 0) →
      LinearIndepOn ℝ (fun j => ((W j, b j) : V m × ℝ)) (S : Set (Fin n))) : Good W b := by
  constructor
  · intro S hS t
    obtain ⟨x, hx⟩ := surj_of_LI W S (h1 S hS) (fun i => b i + t i)
    refine ⟨x, fun i hi => ?_⟩
    show dotProduct (W i) x - b i = t i
    rw [hx i hi]; ring
  · rintro S hS hex ⟨x, hx⟩
    have hLI : LinearIndependent ℝ (fun i : (S : Set (Fin n)) => ((W i, b i) : V m × ℝ)) :=
      h2 S hS hex
    have hspan := hLI.span_eq_top_of_card_eq_finrank' (by simp [hS])
    obtain ⟨L, hL⟩ : ∃ L : V m × ℝ →ₗ[ℝ] ℝ,
        L = (dotL x).comp (LinearMap.fst ℝ (V m) ℝ) - LinearMap.snd ℝ (V m) ℝ := ⟨_, rfl⟩
    have hle : Submodule.span ℝ
        (Set.range fun i : (S : Set (Fin n)) => ((W i, b i) : V m × ℝ)) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hL]
      have := hx i (Finset.mem_coe.1 i.2)
      simpa [dotL, rowFun] using this
    rw [hspan] at hle
    have h01 : L ((0 : V m), (1 : ℝ)) = 0 := LinearMap.mem_ker.1 (hle Submodule.mem_top)
    rw [hL] at h01
    simp [dotL] at h01

/-- Almost surely the Gaussian matrix is in general position. -/
theorem ae_good (n m : ℕ) (b : V n) : ∀ᵐ W ∂law n m, Good W b := by
  have h1 : ∀ᵐ W ∂law n m, ∀ S : Finset (Fin n), S.card ≤ m →
      LinearIndepOn ℝ W (S : Set (Fin n)) := by
    rw [ae_all_iff]; intro S
    by_cases hS : S.card ≤ m
    · filter_upwards [ae_rows n m S hS] with W h _ using h
    · exact Filter.Eventually.of_forall fun W h => absurd h hS
  have h2 : ∀ᵐ W ∂law n m, ∀ S : Finset (Fin n), S.card = m + 1 → (∃ i ∈ S, b i ≠ 0) →
      LinearIndepOn ℝ (fun j => ((W j, b j) : V m × ℝ)) (S : Set (Fin n)) := by
    rw [ae_all_iff]; intro S
    by_cases hS : S.card = m + 1 ∧ ∃ i ∈ S, b i ≠ 0
    · filter_upwards [ae_aug n m b S hS.1 hS.2] with W h _ _ using h
    · exact Filter.Eventually.of_forall fun W h h' => absurd ⟨h, h'⟩ hS
  filter_upwards [h1, h2] with W a c using good_of W b a c

instance (n m : ℕ) : IsProbabilityMeasure (law n m) := by
  unfold law; infer_instance

theorem main_proof (n m : ℕ) (b : V n) :
    (∫ W, regions W b ∂law n m) = val n m b := by
  have h : (fun W => regions W b) =ᵐ[law n m] fun _ => val n m b :=
    (ae_good n m b).mono (fun W hW => count_gen W b hW)
  rw [integral_congr_ae h, integral_const]
  simp

end OMA.P_mo_334933

theorem OMA.solution : type_of% @OMA.S_mo_334933.main := by
  intro n m b
  exact OMA.P_mo_334933.main_proof n m b
