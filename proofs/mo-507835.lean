import OMAStatements.S_mo_507835
import Mathlib

/-!
# Disproof of `OMA.S_mo_507835.main`

We disprove the proposed asymptotic upper bound `1 + 1 / √n` at `n = 7`.
Using a 6-periodic construction on the zero-sum hyperplane in `ℤ^7` governed by the
homomorphism `h(u) = 3 u_0 + 2 u_1 + 3 u_2 + 2 u_3 (mod 6)`, we define neighbor selections
`Rminus` and `Rplus` such that `|Rminus v ∩ Rplus w| ≤ 1` for all `v, w`, while the
asymptotic average density equals `58 / 42 = 29 / 21 ≈ 1.38095 > 1 + 1 / √7 ≈ 1.37796`.
-/

namespace OMA.P_mo_507835

open Finset OMA.S_mo_507835

/-- Coordinate weights in `ZMod 6` defining the 6-periodic coloring on `ℤ^7`. -/
def g : Fin 7 → ZMod 6 := ![3, 2, 3, 2, 0, 0, 0]

/-- The periodic coloring `h : (Fin 7 → ℤ) → ZMod 6`. -/
def h (u : Fin 7 → ℤ) : ZMod 6 := ∑ i : Fin 7, g i * (u i : ZMod 6)

/-- Selected minus-layer directions at each residue class in `ZMod 6`. -/
def Aset : ZMod 6 → Finset (Fin 7)
  | 0 => {0, 1, 2, 3, 4, 5, 6}
  | 1 => {1, 2, 3, 5, 6}
  | 2 => {0, 2, 3, 5, 6}
  | 3 => {2, 5}
  | 4 => {0, 1, 2, 3, 4, 5, 6}
  | 5 => {2, 3, 5}

/-- Selected plus-layer directions at each residue class in `ZMod 6`. -/
def Bset : ZMod 6 → Finset (Fin 7)
  | 0 => {0, 4}
  | 1 => {0, 1, 2, 4, 6}
  | 2 => {0, 1, 3, 4, 6}
  | 3 => {0, 1, 2, 3, 4, 5, 6}
  | 4 => {0, 1, 4}
  | 5 => {0, 1, 2, 3, 4, 5, 6}

/-- Shift a vector in `ℤ^7` by `s` along coordinate `i`. -/
def step (v : Fin 7 → ℤ) (i : Fin 7) (s : ℤ) : Fin 7 → ℤ :=
  fun j => v j + if j = i then s else 0

/-- The selected minus-neighbors of `v`. -/
def Rminus (v : Fin 7 → ℤ) : Finset (Fin 7 → ℤ) :=
  (Finset.univ.filter fun i : Fin 7 => i ∈ Aset (h (step v i (-1)))).image
    (fun i => step v i (-1))

/-- The selected plus-neighbors of `w`. -/
def Rplus (w : Fin 7 → ℤ) : Finset (Fin 7 → ℤ) :=
  (Finset.univ.filter fun j : Fin 7 => j ∈ Bset (h (step w j 1))).image
    (fun j => step w j 1)

/-- Finite verification that the 6-periodic coloring has no conflicting 4-cycles. -/
lemma no_conflict : ∀ (x : ZMod 6) (i j : Fin 7), i ≠ j →
    ¬ (i ∈ Aset x ∧ j ∈ Bset x ∧ j ∈ Aset (x + g i - g j) ∧ i ∈ Bset (x + g i - g j)) := by
  decide

/-- The total weight across all 6 residue classes is 58. -/
lemma sum_weights : ∑ x : ZMod 6, ((Aset x).card + (Bset x).card) = 58 := by
  decide

lemma Rminus_subset (v : Fin 7 → ℤ) : Rminus v ⊆ shiftedNeighbors v (-1) := by
  unfold Rminus shiftedNeighbors step
  exact Finset.image_subset_image (Finset.filter_subset _ _)

lemma Rplus_subset (w : Fin 7 → ℤ) : Rplus w ⊆ shiftedNeighbors w 1 := by
  unfold Rplus shiftedNeighbors step
  exact Finset.image_subset_image (Finset.filter_subset _ _)

lemma step_injective_dir (v : Fin 7 → ℤ) {s : ℤ} (hs : s ≠ 0) :
    Function.Injective (fun i : Fin 7 => step v i s) := by
  intro i j hij
  by_contra hne
  have h1 := congr_fun hij i
  simp [step, hne] at h1
  exact hs h1

lemma step_step_cancel (u : Fin 7 → ℤ) (i : Fin 7) (s : ℤ) :
    step (step u i s) i (-s) = u := by
  ext j
  by_cases hj : j = i <;> simp [step, hj]

lemma h_step (u : Fin 7 → ℤ) (i : Fin 7) (s : ℤ) :
    h (step u i s) = h u + g i * (s : ZMod 6) := by
  unfold h step
  have hterm : ∀ j : Fin 7,
      g j * ((u j + if j = i then s else 0 : ℤ) : ZMod 6) =
        g j * (u j : ZMod 6) + if j = i then g i * (s : ZMod 6) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]; push_cast; ring
    · simp [hj]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma inter_card_le_one (v w : Fin 7 → ℤ) : (Rminus v ∩ Rplus w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u₁ hu₁ u₂ hu₂
  rw [Finset.mem_inter] at hu₁ hu₂
  rcases Finset.mem_image.mp hu₁.1 with ⟨i, hi, hiu₁⟩
  rcases Finset.mem_image.mp hu₁.2 with ⟨j, hj, hju₁⟩
  rcases Finset.mem_image.mp hu₂.1 with ⟨k, hk, hku₂⟩
  rcases Finset.mem_image.mp hu₂.2 with ⟨l, hl, hlu₂⟩
  rw [Finset.mem_filter] at hi hj hk hl
  by_cases hik : i = k
  · rw [← hiu₁, ← hku₂, hik]
  · have hcoord : ∀ r : Fin 7,
        (if r = i then (-1 : ℤ) else 0) - (if r = j then (1 : ℤ) else 0) =
        (if r = k then (-1 : ℤ) else 0) - (if r = l then (1 : ℤ) else 0) := by
      intro r
      have h1 := congr_fun (hiu₁.trans hju₁.symm) r
      have h2 := congr_fun (hku₂.trans hlu₂.symm) r
      simp only [step] at h1 h2
      linarith
    have hri := hcoord i
    have hrk := hcoord k
    simp only [↓reduceIte, hik, Ne.symm hik] at hri hrk
    have hij : i ≠ j := by
      intro h; subst h; simp only [↓reduceIte] at hri
      split_ifs at hri <;> omega
    have hil : i = l := by
      by_contra h; simp only [hij, h, ↓reduceIte] at hri; omega
    have hkj : k = j := by
      by_contra h
      have hkl : k ≠ l := by rw [← hil]; exact Ne.symm hik
      simp only [h, hkl, ↓reduceIte] at hrk; omega
    subst hil; subst hkj
    have hu₂_eq : u₂ = step (step u₁ i 1) k (-1) := by
      rw [← hiu₁, ← hku₂]
      ext r
      simp only [step]
      split_ifs <;> omega
    have hhu₂ : h u₂ = h u₁ + g i - g k := by
      rw [hu₂_eq, h_step, h_step]
      push_cast
      ring
    exfalso
    apply no_conflict (h u₁) i k hij
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hiu₁]; exact hi.2
    · rw [← hju₁]; exact hj.2
    · rw [← hhu₂, ← hku₂]; exact hk.2
    · rw [← hhu₂, ← hlu₂]; exact hl.2

lemma mem_latticeLayer_iff {n N : ℕ} {t : ℤ} {v : Fin n → ℤ} :
    v ∈ latticeLayer n N t ↔
      (∀ i : Fin n, -(N : ℤ) ≤ v i ∧ v i ≤ (N : ℤ)) ∧ (∑ i : Fin n, v i) = t := by
  simp [latticeLayer, Fintype.mem_piFinset, Finset.mem_Icc]

lemma step_mem_minusLayer {N : ℕ} (hN : 1 ≤ N) {u : Fin 7 → ℤ}
    (hu : u ∈ latticeLayer 7 (N - 1) 0) (i : Fin 7) :
    step u i 1 ∈ latticeLayer 7 N 1 := by
  rw [mem_latticeLayer_iff] at hu ⊢
  refine ⟨fun j => ?_, ?_⟩
  · have h := hu.1 j
    simp only [step]
    split_ifs <;> omega
  · unfold step
    simp only [Finset.sum_add_distrib, hu.2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      zero_add]

lemma step_mem_plusLayer {N : ℕ} (hN : 1 ≤ N) {u : Fin 7 → ℤ}
    (hu : u ∈ latticeLayer 7 (N - 1) 0) (j : Fin 7) :
    step u j (-1) ∈ latticeLayer 7 N (-1) := by
  rw [mem_latticeLayer_iff] at hu ⊢
  refine ⟨fun k => ?_, ?_⟩
  · have h := hu.1 k
    simp only [step]
    split_ifs <;> omega
  · unfold step
    simp only [Finset.sum_add_distrib, hu.2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      zero_add]

lemma sum_Aset_le_sum_Rminus {N : ℕ} (hN : 1 ≤ N) :
    ∑ u ∈ latticeLayer 7 (N - 1) 0, (Aset (h u)).card ≤
      ∑ v ∈ latticeLayer 7 N 1, (Rminus v).card := by
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => ⟨step p.1 p.2 1, p.1⟩) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma] at hp ⊢
    refine ⟨step_mem_minusLayer hN hp.1 p.2, ?_⟩
    unfold Rminus
    rw [Finset.mem_image]
    refine ⟨p.2, ?_, step_step_cancel p.1 p.2 1⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [step_step_cancel]
    exact hp.2
  · intro p₁ _ p₂ _ heq
    have hfst : p₁.1 = p₂.1 := congr_arg Sigma.snd heq
    have hsnd : step p₁.1 p₁.2 1 = step p₂.1 p₂.2 1 := congr_arg Sigma.fst heq
    rw [hfst] at hsnd
    have hdir : p₁.2 = p₂.2 := step_injective_dir p₂.1 (by norm_num) hsnd
    cases p₁; cases p₂
    simp only at hfst hdir
    subst hfst; subst hdir; rfl

lemma sum_Bset_le_sum_Rplus {N : ℕ} (hN : 1 ≤ N) :
    ∑ u ∈ latticeLayer 7 (N - 1) 0, (Bset (h u)).card ≤
      ∑ w ∈ latticeLayer 7 N (-1), (Rplus w).card := by
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => ⟨step p.1 p.2 (-1), p.1⟩) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma] at hp ⊢
    refine ⟨step_mem_plusLayer hN hp.1 p.2, ?_⟩
    unfold Rplus
    rw [Finset.mem_image]
    refine ⟨p.2, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hc : step (step p.1 p.2 (-1)) p.2 1 = p.1 := by
        simpa using step_step_cancel p.1 p.2 (-1)
      rw [hc]
      exact hp.2
    · simpa using step_step_cancel p.1 p.2 (-1)
  · intro p₁ _ p₂ _ heq
    have hfst : p₁.1 = p₂.1 := congr_arg Sigma.snd heq
    have hsnd : step p₁.1 p₁.2 (-1) = step p₂.1 p₂.2 (-1) := congr_arg Sigma.fst heq
    rw [hfst] at hsnd
    have hdir : p₁.2 = p₂.2 := step_injective_dir p₂.1 (by norm_num) hsnd
    cases p₁; cases p₂
    simp only at hfst hdir
    subst hfst; subst hdir; rfl

/-- Shift by `k * (e_0 - e_1)`, which preserves coordinate sum and adds `k` to `h`. -/
def shiftK (k : ℕ) (u : Fin 7 → ℤ) : Fin 7 → ℤ :=
  fun j => u j + (if j = 0 then (k : ℤ) else 0) - (if j = 1 then (k : ℤ) else 0)

lemma shiftK_injective (k : ℕ) : Function.Injective (shiftK k) := by
  intro u v huv
  ext j
  have := congr_fun huv j
  simp only [shiftK] at this
  omega

lemma h_shiftK (k : ℕ) (u : Fin 7 → ℤ) : h (shiftK k u) = h u + (k : ZMod 6) := by
  unfold h shiftK
  have hterm : ∀ j : Fin 7,
      g j * ((u j + (if j = 0 then (k : ℤ) else 0) - (if j = 1 then (k : ℤ) else 0) : ℤ) : ZMod 6) =
        g j * (u j : ZMod 6) + (if j = 0 then g 0 * (k : ZMod 6) else 0) -
          (if j = 1 then g 1 * (k : ZMod 6) else 0) := by
    intro j
    fin_cases j <;> simp [g] <;> ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hg : g 0 - g 1 = 1 := by decide
  linear_combination (k : ZMod 6) * hg

lemma shiftK_mem_inner {N k : ℕ} (hN : 7 ≤ N) (hk : k < 6) {u : Fin 7 → ℤ}
    (hu : u ∈ latticeLayer 7 (N - 7) 0) :
    shiftK k u ∈ latticeLayer 7 (N - 1) 0 := by
  rw [mem_latticeLayer_iff] at hu ⊢
  refine ⟨fun j => ?_, ?_⟩
  · have h := hu.1 j
    simp only [shiftK]
    split_ifs <;> omega
  · unfold shiftK
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hu.2,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

lemma core_card_le_six_mul_fiber {N : ℕ} (hN : 7 ≤ N) (s : ZMod 6) :
    (latticeLayer 7 (N - 7) 0).card ≤
      6 * ((latticeLayer 7 (N - 1) 0).filter (fun u => h u = s)).card := by
  have hpart : (latticeLayer 7 (N - 7) 0).card =
      ∑ r : ZMod 6, ((latticeLayer 7 (N - 7) 0).filter (fun u => h u = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp
    · intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      rw [Finset.mem_filter] at hu₁ hu₂
      exact hne (hu₁.2.symm.trans hu₂.2)
  rw [hpart]
  have hle : ∀ r : ZMod 6,
      ((latticeLayer 7 (N - 7) 0).filter (fun u => h u = r)).card ≤
        ((latticeLayer 7 (N - 1) 0).filter (fun u => h u = s)).card := by
    intro r
    let k : ℕ := (s - r).val
    have hk : k < 6 := ZMod.val_lt (s - r)
    refine Finset.card_le_card_of_injOn (shiftK k) ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter] at hu ⊢
      refine ⟨shiftK_mem_inner hN hk hu.1, ?_⟩
      rw [h_shiftK, hu.2]
      have hkcast : (k : ZMod 6) = s - r := ZMod.natCast_zmod_val (s - r)
      rw [hkcast]
      ring
    · intro u _ v _ huv
      exact shiftK_injective k huv
  calc ∑ r : ZMod 6, ((latticeLayer 7 (N - 7) 0).filter (fun u => h u = r)).card
      ≤ ∑ _r : ZMod 6, ((latticeLayer 7 (N - 1) 0).filter (fun u => h u = s)).card :=
        Finset.sum_le_sum (fun r _ => hle r)
    _ = 6 * ((latticeLayer 7 (N - 1) 0).filter (fun u => h u = s)).card := by
        simp [ZMod.card]

lemma core_lower_bound_total {N : ℕ} (hN : 7 ≤ N) :
    58 * (latticeLayer 7 (N - 7) 0).card ≤
      6 * ((∑ v ∈ latticeLayer 7 N 1, (Rminus v).card) +
        (∑ w ∈ latticeLayer 7 N (-1), (Rplus w).card)) := by
  have h1 : 1 ≤ N := by omega
  have hsum_inner :
      ∑ u ∈ latticeLayer 7 (N - 1) 0, ((Aset (h u)).card + (Bset (h u)).card) ≤
        (∑ v ∈ latticeLayer 7 N 1, (Rminus v).card) +
          (∑ w ∈ latticeLayer 7 N (-1), (Rplus w).card) := by
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (sum_Aset_le_sum_Rminus h1) (sum_Bset_le_sum_Rplus h1)
  have hfiber :
      ∑ u ∈ latticeLayer 7 (N - 1) 0, ((Aset (h u)).card + (Bset (h u)).card) =
        ∑ s : ZMod 6,
          ((Aset s).card + (Bset s).card) *
            ((latticeLayer 7 (N - 1) 0).filter (fun u => h u = s)).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := (Finset.univ : Finset (ZMod 6)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hconst : ∀ u ∈ (latticeLayer 7 (N - 1) 0).filter (fun u => h u = s),
        ((Aset (h u)).card + (Bset (h u)).card) = ((Aset s).card + (Bset s).card) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [hu.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 58 * (latticeLayer 7 (N - 7) 0).card
      = (∑ s : ZMod 6, ((Aset s).card + (Bset s).card)) * (latticeLayer 7 (N - 7) 0).card := by
        rw [sum_weights]
    _ = ∑ s : ZMod 6, ((Aset s).card + (Bset s).card) * (latticeLayer 7 (N - 7) 0).card := by
        rw [Finset.sum_mul]
    _ ≤ ∑ s : ZMod 6, ((Aset s).card + (Bset s).card) *
          (6 * ((latticeLayer 7 (N - 1) 0).filter (fun u => h u = s)).card) := by
        refine Finset.sum_le_sum (fun s _ => Nat.mul_le_mul_left _ (core_card_le_six_mul_fiber hN s))
    _ = 6 * ∑ s : ZMod 6, ((Aset s).card + (Bset s).card) *
          ((latticeLayer 7 (N - 1) 0).filter (fun u => h u = s)).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => by ring)
    _ = 6 * ∑ u ∈ latticeLayer 7 (N - 1) 0, ((Aset (h u)).card + (Bset (h u)).card) := by
        rw [hfiber]
    _ ≤ 6 * ((∑ v ∈ latticeLayer 7 N 1, (Rminus v).card) +
          (∑ w ∈ latticeLayer 7 N (-1), (Rplus w).card)) :=
        Nat.mul_le_mul_left 6 hsum_inner

lemma minusLayer_card_le_zeroLayer (N : ℕ) :
    (latticeLayer 7 N 1).card ≤ (latticeLayer 7 (N + 1) 0).card := by
  refine Finset.card_le_card_of_injOn (fun v => step v 0 (-1)) ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe, mem_latticeLayer_iff] at hv ⊢
    refine ⟨fun j => ?_, ?_⟩
    · have h := hv.1 j
      simp only [step]
      split_ifs <;> omega
    · unfold step
      simp only [Finset.sum_add_distrib, hv.2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
  · intro u _ v _ huv
    ext j
    have := congr_fun huv j
    simp only [step] at this
    omega

/-- Lower bound on `(latticeLayer 7 (6 * K) 0).card` via embedding `[-K, K]^6`. -/
lemma zeroLayer_card_lower (K : ℕ) :
    (2 * K + 1) ^ 6 ≤ (latticeLayer 7 (6 * K) 0).card := by
  let S : Finset (Fin 6 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 6 => Finset.Icc (-(K : ℤ)) (K : ℤ))
  have hScard : S.card = (2 * K + 1) ^ 6 := by
    simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    congr 1
    omega
  rw [← hScard]
  let f : (Fin 6 → ℤ) → (Fin 7 → ℤ) := fun x j =>
    if h : j.val < 6 then x ⟨j.val, h⟩ else -(∑ i : Fin 6, x i)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, S, Fintype.mem_piFinset, mem_latticeLayer_iff] at hx ⊢
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j.val < 6
      · simp only [f, hj, ↓reduceDIte]
        have hxj := Finset.mem_Icc.mp (hx ⟨j.val, hj⟩)
        omega
      · simp only [f, hj, ↓reduceDIte]
        have hsum_le : ∑ i : Fin 6, x i ≤ ∑ _i : Fin 6, (K : ℤ) :=
          Finset.sum_le_sum (fun i _ => (Finset.mem_Icc.mp (hx i)).2)
        have hle_sum : ∑ _i : Fin 6, (-(K : ℤ)) ≤ ∑ i : Fin 6, x i :=
          Finset.sum_le_sum (fun i _ => (Finset.mem_Icc.mp (hx i)).1)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le hle_sum
        omega
    · rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin 6, f x i.castSucc = x i := fun i => by
        simp [f, i.isLt]
      simp [hcast, f]
  · intro x _ y _ hxy
    ext i
    have := congr_fun hxy i.castSucc
    simpa [f, i.isLt] using this

/-- Upper bound on the boundary `latticeLayer 7 (M + 8) 0 \ latticeLayer 7 M 0`. -/
lemma boundary_card_upper (M : ℕ) :
    (latticeLayer 7 (M + 8) 0 \ latticeLayer 7 M 0).card ≤ 112 * (2 * M + 17) ^ 5 := by
  let B := latticeLayer 7 (M + 8) 0 \ latticeLayer 7 M 0
  let R : Finset ℤ := Finset.Icc (-(M + 8 : ℤ)) (-(M + 1 : ℤ)) ∪ Finset.Icc ((M + 1 : ℤ)) ((M + 8 : ℤ))
  have hRcard : R.card ≤ 16 := by
    calc R.card ≤ (Finset.Icc (-(M + 8 : ℤ)) (-(M + 1 : ℤ))).card +
          (Finset.Icc ((M + 1 : ℤ)) ((M + 8 : ℤ))).card := Finset.card_union_le _ _
      _ = 16 := by
          simp only [Int.card_Icc]
          omega
  let Q : Finset (Fin 5 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 5 => Finset.Icc (-(M + 8 : ℤ)) ((M + 8 : ℤ)))
  have hQcard : Q.card = (2 * M + 17) ^ 5 := by
    simp only [Q, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    congr 1
    omega
  have hsub : B ⊆ Finset.univ.biUnion (fun i : Fin 7 =>
      B.filter (fun u => u i ∈ R)) := by
    intro u hu
    rw [Finset.mem_biUnion]
    rw [Finset.mem_sdiff, mem_latticeLayer_iff, mem_latticeLayer_iff] at hu
    have hnotall : ¬ ∀ i : Fin 7, -(M : ℤ) ≤ u i ∧ u i ≤ (M : ℤ) := fun hall =>
      hu.2 ⟨hall, hu.1.2⟩
    push Not at hnotall
    rcases hnotall with ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(mem_latticeLayer_iff.mpr hu.1), fun h => hu.2 (mem_latticeLayer_iff.mp h)⟩, ?_⟩⟩
    have hbd := hu.1.1 i
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    by_cases hle : -(M : ℤ) ≤ u i
    · right; have := hi hle; omega
    · left; omega
  calc B.card
      ≤ (Finset.univ.biUnion (fun i : Fin 7 => B.filter (fun u => u i ∈ R))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin 7, (B.filter (fun u => u i ∈ R)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 7, (16 * (2 * M + 17) ^ 5) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        let i' : Fin 7 := i + 1
        have hii' : i ≠ i' := by
          intro h; fin_cases i <;> simp [i'] at h
        let S5 : Finset (Fin 7) := (Finset.univ.erase i).erase i'
        have hS5card : S5.card = 5 := by
          have hi'_mem : i' ∈ (Finset.univ : Finset (Fin 7)).erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hii', Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hi'_mem, Finset.card_erase_of_mem (Finset.mem_univ i)]
          decide
        let e : Fin 5 ≃ S5 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS5card])).symm
        calc (B.filter (fun u => u i ∈ R)).card
            ≤ (R ×ˢ Q).card := by
              refine Finset.card_le_card_of_injOn (fun u => (u i, fun k : Fin 5 => u (e k).1)) ?_ ?_
              · intro u hu
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hu ⊢
                refine ⟨hu.2, Fintype.mem_piFinset.mpr (fun k => ?_)⟩
                have hmem := (mem_latticeLayer_iff.mp (Finset.mem_sdiff.mp hu.1).1).1 (e k).1
                rw [Finset.mem_Icc]
                omega
              · intro u hu v hv heq
                simp only [Finset.mem_coe, Finset.mem_filter] at hu hv
                have hu0 := (mem_latticeLayer_iff.mp (Finset.mem_sdiff.mp hu.1).1).2
                have hv0 := (mem_latticeLayer_iff.mp (Finset.mem_sdiff.mp hv.1).1).2
                have h1 : u i = v i := congr_arg Prod.fst heq
                have h2 : ∀ k : Fin 5, u (e k).1 = v (e k).1 := fun k =>
                  congr_fun (congr_arg Prod.snd heq) k
                have hall_ne : ∀ j : Fin 7, j ≠ i' → u j = v j := by
                  intro j hj
                  by_cases hji : j = i
                  · rw [hji]; exact h1
                  · have hjS5 : j ∈ S5 := Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩
                    have := h2 (e.symm ⟨j, hjS5⟩)
                    simpa using this
                have hi'_eq : u i' = v i' := by
                  have hsu : u i' + ∑ j ∈ Finset.univ.erase i', u j = 0 := by
                    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i')]; exact hu0
                  have hsv : v i' + ∑ j ∈ Finset.univ.erase i', v j = 0 := by
                    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i')]; exact hv0
                  have hsum_eq : ∑ j ∈ Finset.univ.erase i', u j = ∑ j ∈ Finset.univ.erase i', v j :=
                    Finset.sum_congr rfl (fun j hj => hall_ne j (Finset.mem_erase.mp hj).1)
                  omega
                ext j
                by_cases hj : j = i'
                · rw [hj]; exact hi'_eq
                · exact hall_ne j hj
          _ = R.card * Q.card := Finset.card_product R Q
          _ ≤ 16 * (2 * M + 17) ^ 5 := by
              rw [hQcard]
              exact Nat.mul_le_mul_right _ hRcard
    _ = 112 * (2 * M + 17) ^ 5 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

lemma minusLayer_le_core_scaled {K : ℕ} (hK : 1000000000 ≤ K) :
    1000 * (latticeLayer 7 (6 * K + 7) 1).card ≤ 1001 * (latticeLayer 7 (6 * K) 0).card := by
  have h1 : (latticeLayer 7 (6 * K + 7) 1).card ≤ (latticeLayer 7 (6 * K + 8) 0).card :=
    minusLayer_card_le_zeroLayer (6 * K + 7)
  have hsub : latticeLayer 7 (6 * K) 0 ⊆ latticeLayer 7 (6 * K + 8) 0 := by
    intro u hu
    rw [mem_latticeLayer_iff] at hu ⊢
    refine ⟨fun i => ?_, hu.2⟩
    have := hu.1 i
    omega
  have hsplit : (latticeLayer 7 (6 * K + 8) 0).card =
      (latticeLayer 7 (6 * K) 0).card +
        (latticeLayer 7 (6 * K + 8) 0 \ latticeLayer 7 (6 * K) 0).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub
    omega
  have hbd : (latticeLayer 7 (6 * K + 8) 0 \ latticeLayer 7 (6 * K) 0).card ≤
      112 * (2 * (6 * K) + 17) ^ 5 := boundary_card_upper (6 * K)
  have hlow : (2 * K + 1) ^ 6 ≤ (latticeLayer 7 (6 * K) 0).card := zeroLayer_card_lower K
  have hpoly : 1000 * (112 * (2 * (6 * K) + 17) ^ 5) ≤ (2 * K + 1) ^ 6 := by
    have hstep1 : 2 * (6 * K) + 17 ≤ 13 * K := by omega
    have hstep2 : (2 * (6 * K) + 17) ^ 5 ≤ (13 * K) ^ 5 := Nat.pow_le_pow_left hstep1 5
    have hstep3 : (2 * K) ^ 6 ≤ (2 * K + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    calc 1000 * (112 * (2 * (6 * K) + 17) ^ 5)
        ≤ 1000 * (112 * (13 * K) ^ 5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep2)
      _ = 41584816000 * K ^ 5 := by ring
      _ ≤ 64 * K * K ^ 5 := by
          apply Nat.mul_le_mul_right
          omega
      _ = (2 * K) ^ 6 := by ring
      _ ≤ (2 * K + 1) ^ 6 := hstep3
  omega

end OMA.P_mo_507835

/-- Disproof of `OMA.S_mo_507835.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507835.main) := by
  intro hmain
  rcases hmain 7 (by norm_num) (1 / 1000 : ℝ) (by norm_num) with ⟨N₀, _, hN⟩
  let K : ℕ := max N₀ 1000000000
  have hK : 1000000000 ≤ K := le_max_right _ _
  let N : ℕ := 6 * K + 7
  have hNge : N₀ ≤ N := by
    have : N₀ ≤ K := le_max_left _ _
    omega
  have hbound := hN N hNge OMA.P_mo_507835.Rminus OMA.P_mo_507835.Rplus
    (fun v _ => OMA.P_mo_507835.Rminus_subset v)
    (fun w _ => OMA.P_mo_507835.Rplus_subset w)
    (fun v _ w _ => OMA.P_mo_507835.inter_card_le_one v w)
  have hcore_tot : 58 * (OMA.S_mo_507835.latticeLayer 7 (6 * K) 0).card ≤
      6 * ((∑ v ∈ OMA.S_mo_507835.latticeLayer 7 N 1, (OMA.P_mo_507835.Rminus v).card) +
        (∑ w ∈ OMA.S_mo_507835.latticeLayer 7 N (-1), (OMA.P_mo_507835.Rplus w).card)) := by
    have h7 : 7 ≤ N := by omega
    have hsub : N - 7 = 6 * K := by omega
    simpa [hsub] using OMA.P_mo_507835.core_lower_bound_total h7
  have hminus_le : 1000 * (OMA.S_mo_507835.latticeLayer 7 N 1).card ≤
      1001 * (OMA.S_mo_507835.latticeLayer 7 (6 * K) 0).card :=
    OMA.P_mo_507835.minusLayer_le_core_scaled hK
  have hcore_pos : 0 < (OMA.S_mo_507835.latticeLayer 7 (6 * K) 0).card := by
    have hlow := OMA.P_mo_507835.zeroLayer_card_lower K
    have hpos : 0 < (2 * K + 1) ^ 6 := by positivity
    omega
  have hminus_pos : 0 < (OMA.S_mo_507835.latticeLayer 7 N 1).card := by
    have hmem : (fun i : Fin 7 => if i = 0 then (1 : ℤ) else 0) ∈
        OMA.S_mo_507835.latticeLayer 7 N 1 := by
      rw [OMA.P_mo_507835.mem_latticeLayer_iff]
      refine ⟨fun i => ?_, ?_⟩
      · split_ifs <;> omega
      · simp
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hcore_tot_r :
      (58 : ℝ) * ((OMA.S_mo_507835.latticeLayer 7 (6 * K) 0).card : ℝ) ≤
        6 * (((∑ v ∈ OMA.S_mo_507835.latticeLayer 7 N 1, (OMA.P_mo_507835.Rminus v).card) +
          (∑ w ∈ OMA.S_mo_507835.latticeLayer 7 N (-1), (OMA.P_mo_507835.Rplus w).card) : ℕ) : ℝ) := by
    exact_mod_cast hcore_tot
  have hminus_le_r :
      (1000 : ℝ) * ((OMA.S_mo_507835.latticeLayer 7 N 1).card : ℝ) ≤
        1001 * ((OMA.S_mo_507835.latticeLayer 7 (6 * K) 0).card : ℝ) := by
    exact_mod_cast hminus_le
  have hcore_pos_r : (0 : ℝ) < ((OMA.S_mo_507835.latticeLayer 7 (6 * K) 0).card : ℝ) := by
    exact_mod_cast hcore_pos
  have hminus_pos_r : (0 : ℝ) < ((OMA.S_mo_507835.latticeLayer 7 N 1).card : ℝ) := by
    exact_mod_cast hminus_pos
  have hden_pos : (0 : ℝ) < (7 : ℝ) * ((OMA.S_mo_507835.latticeLayer 7 N 1).card : ℝ) := by
    positivity
  dsimp only at hbound
  have hbound' :
      (((∑ v ∈ OMA.S_mo_507835.latticeLayer 7 N 1, (OMA.P_mo_507835.Rminus v).card) +
        (∑ w ∈ OMA.S_mo_507835.latticeLayer 7 N (-1), (OMA.P_mo_507835.Rplus w).card) : ℕ) : ℝ) ≤
        (1 + (Real.sqrt 7)⁻¹ + 1 / 1000) *
          ((7 : ℝ) * ((OMA.S_mo_507835.latticeLayer 7 N 1).card : ℝ)) := by
    have h7cast : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
    rw [h7cast] at hbound
    exact (div_le_iff₀ hden_pos).mp hbound
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (2645 / 1000 : ℝ) < Real.sqrt 7 := by
    nlinarith
  have hinv_lt : (Real.sqrt 7)⁻¹ < 1000 / 2645 := by
    rw [inv_lt_iff_one_lt_mul₀ hsqrt_pos]
    linarith
  nlinarith
