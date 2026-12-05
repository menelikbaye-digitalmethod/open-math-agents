import OMAStatements.S_oeis_a164141
import Mathlib

namespace OMA.S_oeis_a164141_Proof

open Finset PowerSeries

-- Part 1: Prepending DP for counting strings of length n + 2 with diff = #(001) - #(010)

private def dp : ℕ → Fin 4 → ℤ → ℕ
  | 0, _, d => if d = 0 then 1 else 0
  | n + 1, 0, d => dp n 0 d + dp n 1 (d - 1)
  | n + 1, 1, d => dp n 2 (d + 1) + dp n 3 d
  | n + 1, 2, d => dp n 0 d + dp n 1 d
  | n + 1, 3, d => dp n 2 d + dp n 3 d

private def stateBits (s : Fin 4) : Bool × Bool :=
  match s with
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (true, false)
  | ⟨3, _⟩ => (true, true)

private def diffVal (l : List Bool) : ℤ :=
  (OMA.S_oeis_a164141.cnt001 l : ℤ) - (OMA.S_oeis_a164141.cnt010 l : ℤ)

private def binLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
      (binLists n).image (fun l => false :: l) ∪
      (binLists n).image (fun l => true :: l)

private lemma mem_binLists (n : ℕ) (l : List Bool) :
    l ∈ binLists n ↔ l.length = n := by
  induction n generalizing l with
  | zero =>
    simp only [binLists, mem_singleton]
    exact ⟨fun h => by subst h; rfl, List.eq_nil_of_length_eq_zero⟩
  | succ n ih =>
    simp only [binLists, mem_union, mem_image]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · simp [(ih t).mp ht]
      · simp [(ih t).mp ht]
    · intro hlen
      cases l with
      | nil => simp at hlen
      | cons b t =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases b
        · left; exact ⟨t, (ih t).mpr hlen, rfl⟩
        · right; exact ⟨t, (ih t).mpr hlen, rfl⟩

private def dpSet (n : ℕ) (s : Fin 4) (d : ℤ) : Finset (List Bool) :=
  (binLists (n + 2)).filter fun l =>
    l.head? = some (stateBits s).1 ∧
    l.tail.head? = some (stateBits s).2 ∧
    diffVal l = d

private lemma card_dpSet (n : ℕ) : ∀ (s : Fin 4) (d : ℤ), (dpSet n s d).card = dp n s d := by
  induction n with
  | zero =>
    intro s d
    have hsub : dpSet 0 s d = if d = 0 then {[(stateBits s).1, (stateBits s).2]} else ∅ := by
      ext l
      simp only [dpSet, mem_filter, mem_binLists]
      split_ifs with hd
      · subst hd
        simp only [mem_singleton]
        constructor
        · rintro ⟨hlen, h1, h2, _⟩
          cases l with
          | nil => simp at hlen
          | cons a t =>
            cases t with
            | nil => simp at hlen
            | cons b t2 =>
              cases t2 with
              | nil =>
                simp at h1 h2
                rw [h1, h2]
              | cons _ _ => simp at hlen
        · rintro rfl
          refine ⟨rfl, rfl, rfl, ?_⟩
          simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010]
      · simp only [notMem_empty, iff_false]
        rintro ⟨hlen, _, _, hdiff⟩
        cases l with
        | nil => simp at hlen
        | cons a t =>
          cases t with
          | nil => simp at hlen
          | cons b t2 =>
            cases t2 with
            | nil =>
              simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010] at hdiff
              exact hd hdiff.symm
            | cons _ _ => simp at hlen
    rw [hsub]
    simp only [dp]
    split_ifs <;> simp
  | succ n ih =>
    intro s d
    have hsplit : ∀ (a b : Bool) (s1 s2 : Fin 4) (d1 d2 : ℤ),
        (stateBits s).1 = a → (stateBits s).2 = b →
        stateBits s1 = (b, false) → stateBits s2 = (b, true) →
        (∀ rest, diffVal (a :: b :: false :: rest) = d ↔ diffVal (b :: false :: rest) = d1) →
        (∀ rest, diffVal (a :: b :: true :: rest) = d ↔ diffVal (b :: true :: rest) = d2) →
        (dpSet (n + 1) s d).card = dp n s1 d1 + dp n s2 d2 := by
      intro a b s1 s2 d1 d2 ha hb hs1 hs2 hd1 hd2
      have heq : dpSet (n + 1) s d =
          (dpSet n s1 d1).image (fun t => a :: t) ∪ (dpSet n s2 d2).image (fun t => a :: t) := by
        ext l
        simp only [dpSet, mem_filter, mem_binLists, mem_union, mem_image, ha, hb, hs1, hs2]
        constructor
        · rintro ⟨hlen, h1, h2, hdiff⟩
          cases l with
          | nil => simp at hlen
          | cons x t =>
            cases t with
            | nil => simp at hlen
            | cons y t2 =>
              cases t2 with
              | nil => simp at hlen
              | cons z rest =>
                simp only [List.head?_cons, List.tail_cons, Option.some.injEq] at h1 h2
                subst h1; subst h2
                simp only [List.length_cons, Nat.succ.injEq] at hlen
                cases z
                · left
                  refine ⟨y :: false :: rest, ⟨by simp [hlen], rfl, rfl, (hd1 rest).mp hdiff⟩, rfl⟩
                · right
                  refine ⟨y :: true :: rest, ⟨by simp [hlen], rfl, rfl, (hd2 rest).mp hdiff⟩, rfl⟩
        · rintro (⟨t, ⟨hlen, h1, h2, hdiff⟩, rfl⟩ | ⟨t, ⟨hlen, h1, h2, hdiff⟩, rfl⟩)
          · cases t with
            | nil => simp at hlen
            | cons y t2 =>
              cases t2 with
              | nil => simp at hlen
              | cons z rest =>
                simp only [List.head?_cons, List.tail_cons, Option.some.injEq] at h1 h2
                subst h1; subst h2
                exact ⟨by simp [hlen], rfl, rfl, (hd1 rest).mpr hdiff⟩
          · cases t with
            | nil => simp at hlen
            | cons y t2 =>
              cases t2 with
              | nil => simp at hlen
              | cons z rest =>
                simp only [List.head?_cons, List.tail_cons, Option.some.injEq] at h1 h2
                subst h1; subst h2
                exact ⟨by simp [hlen], rfl, rfl, (hd2 rest).mpr hdiff⟩
      have hdisj : Disjoint ((dpSet n s1 d1).image (fun t => a :: t))
          ((dpSet n s2 d2).image (fun t => a :: t)) := by
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        rcases mem_image.mp hl1 with ⟨t1, ht1, rfl⟩
        rcases mem_image.mp hl2 with ⟨t2, ht2, heq'⟩
        have ht : t1 = t2 := ((List.cons.inj heq').2).symm
        subst ht
        simp only [dpSet, mem_filter, hs1, hs2] at ht1 ht2
        have h := ht1.2.2.1.symm.trans ht2.2.2.1
        simp at h
      have hinj : Function.Injective (fun t : List Bool => a :: t) :=
        fun _ _ h => (List.cons.inj h).2
      rw [heq, card_union_of_disjoint hdisj, card_image_of_injective _ hinj,
        card_image_of_injective _ hinj, ih s1 d1, ih s2 d2]
    fin_cases s
    · simp only [dp]
      exact hsplit false false 0 1 d (d - 1) rfl rfl rfl rfl
        (fun rest => by simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010])
        (fun rest => by
          simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010]
          omega)
    · simp only [dp]
      exact hsplit false true 2 3 (d + 1) d rfl rfl rfl rfl
        (fun rest => by
          simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010]
          omega)
        (fun rest => by simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010])
    · simp only [dp]
      exact hsplit true false 0 1 d d rfl rfl rfl rfl
        (fun rest => by simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010])
        (fun rest => by simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010])
    · simp only [dp]
      exact hsplit true true 2 3 d d rfl rfl rfl rfl
        (fun rest => by simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010])
        (fun rest => by simp [diffVal, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010])

private lemma a164141_zero : OMA.S_oeis_a164141.a164141 0 = 1 := by
  unfold OMA.S_oeis_a164141.a164141
  simp [OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010]

private lemma a164141_one : OMA.S_oeis_a164141.a164141 1 = 2 := by
  unfold OMA.S_oeis_a164141.a164141
  have h : (Finset.univ.filter fun s : Fin 1 → Bool =>
      OMA.S_oeis_a164141.cnt001 ((List.finRange 1).map s) =
        OMA.S_oeis_a164141.cnt010 ((List.finRange 1).map s)) = Finset.univ := by
    ext s
    simp [List.finRange_succ, OMA.S_oeis_a164141.cnt001, OMA.S_oeis_a164141.cnt010]
  rw [h, Finset.card_univ]
  simp

private lemma a164141_add_two (n : ℕ) :
    OMA.S_oeis_a164141.a164141 (n + 2) = dp n 0 0 + dp n 1 0 + dp n 2 0 + dp n 3 0 := by
  unfold OMA.S_oeis_a164141.a164141
  have hbij : ((Finset.univ : Finset (Fin (n + 2) → Bool)).filter
      fun s => OMA.S_oeis_a164141.cnt001 ((List.finRange (n + 2)).map s) =
        OMA.S_oeis_a164141.cnt010 ((List.finRange (n + 2)).map s)).card =
      ((binLists (n + 2)).filter fun l => diffVal l = 0).card := by
    refine Finset.card_bij (fun s _ => (List.finRange (n + 2)).map s) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨(mem_binLists (n + 2) _).mpr (by simp), ?_⟩
      unfold diffVal
      omega
    · intro s₁ _ s₂ _ heq
      funext i
      have h1 := congrArg (fun l => l[i.val]?) heq
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by simp)] at h1
      simpa using h1
    · intro l hl
      rw [Finset.mem_filter] at hl
      have hlen : l.length = n + 2 := (mem_binLists (n + 2) l).mp hl.1
      have hdiff : diffVal l = 0 := hl.2
      unfold diffVal at hdiff
      let s : Fin (n + 2) → Bool := fun i => l[i.val]'(by omega)
      have hmap : (List.finRange (n + 2)).map s = l := by
        apply List.ext_getElem (by simp [hlen])
        intro i _ _; simp [s]
      refine ⟨s, ?_, hmap⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hmap]; omega⟩
  rw [hbij]
  have hunion : (binLists (n + 2)).filter (fun l => diffVal l = 0) =
      (Finset.univ : Finset (Fin 4)).biUnion (fun s => dpSet n s 0) := by
    ext l
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, dpSet, mem_binLists]
    constructor
    · rintro ⟨hlen, hd⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        cases t with
        | nil => simp at hlen
        | cons b rest =>
          cases a <;> cases b
          · exact ⟨0, hlen, rfl, rfl, hd⟩
          · exact ⟨1, hlen, rfl, rfl, hd⟩
          · exact ⟨2, hlen, rfl, rfl, hd⟩
          · exact ⟨3, hlen, rfl, rfl, hd⟩
    · rintro ⟨_, hlen, _, _, hd⟩
      exact ⟨hlen, hd⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (fun s => dpSet n s 0) := by
    intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [dpSet, mem_filter] at h1 h2
    have e1 : (stateBits s₁).1 = (stateBits s₂).1 := by
      have := h1.2.1.symm.trans h2.2.1; simpa using this
    have e2 : (stateBits s₁).2 = (stateBits s₂).2 := by
      have := h1.2.2.1.symm.trans h2.2.2.1; simpa using this
    fin_cases s₁ <;> fin_cases s₂ <;> simp [stateBits] at e1 e2 <;> exact hne rfl
  rw [hunion, Finset.card_biUnion hdisj]
  simp only [Fin.sum_univ_four, card_dpSet]

-- Part 2: Formal power series equations for F s d

private noncomputable def F (s : Fin 4) (d : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (dp n s d : ℚ))

private noncomputable def delta (d : ℤ) : PowerSeries ℚ :=
  if d = 0 then 1 else 0

private lemma coeff_delta (d : ℤ) (n : ℕ) :
    PowerSeries.coeff n (delta d) = if d = 0 ∧ n = 0 then 1 else 0 := by
  unfold delta
  split_ifs <;> simp_all [PowerSeries.coeff_one]

private lemma F0_eq (d : ℤ) :
    (1 - X) * F 0 d = delta d + X * F 1 (d - 1) := by
  ext n
  cases n with
  | zero =>
    simp [F, delta, dp, sub_mul]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul, coeff_delta]
    have h0 : ¬ (d = 0 ∧ n + 1 = 0) := by omega
    rw [if_neg h0, zero_add]
    simp only [F, PowerSeries.coeff_mk, dp]
    push_cast
    ring

private lemma F1_eq (d : ℤ) :
    F 1 d = delta d + X * F 2 (d + 1) + X * F 3 d := by
  ext n
  cases n with
  | zero =>
    simp [F, delta, dp]
  | succ n =>
    simp only [map_add, PowerSeries.coeff_succ_X_mul, coeff_delta]
    have h0 : ¬ (d = 0 ∧ n + 1 = 0) := by omega
    rw [if_neg h0, zero_add]
    simp only [F, PowerSeries.coeff_mk, dp]
    push_cast
    ring

private lemma F2_eq (d : ℤ) :
    F 2 d = delta d + X * F 0 d + X * F 1 d := by
  ext n
  cases n with
  | zero =>
    simp [F, delta, dp]
  | succ n =>
    simp only [map_add, PowerSeries.coeff_succ_X_mul, coeff_delta]
    have h0 : ¬ (d = 0 ∧ n + 1 = 0) := by omega
    rw [if_neg h0, zero_add]
    simp only [F, PowerSeries.coeff_mk, dp]
    push_cast
    ring

private lemma F3_eq (d : ℤ) :
    (1 - X) * F 3 d = delta d + X * F 2 d := by
  ext n
  cases n with
  | zero =>
    simp [F, delta, dp, sub_mul]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul, coeff_delta]
    have h0 : ¬ (d = 0 ∧ n + 1 = 0) := by omega
    rw [if_neg h0, zero_add]
    simp only [F, PowerSeries.coeff_mk, dp]
    push_cast
    ring

private noncomputable def aPoly : PowerSeries ℚ := (1 - X) ^ 2 - 2 * X ^ 3 * (1 - X)
private noncomputable def bPoly : PowerSeries ℚ := X ^ 2 * (1 - X) ^ 2
private noncomputable def cPoly : PowerSeries ℚ := X ^ 4
private noncomputable def EPoly : PowerSeries ℚ := 1 - 2 * X + X ^ 2 - 4 * X ^ 3 + 4 * X ^ 4
private noncomputable def DPoly : PowerSeries ℚ := (1 - X) ^ 2 * EPoly

private lemma D_eq_disc : DPoly = aPoly ^ 2 - 4 * bPoly * cPoly := by
  unfold DPoly EPoly aPoly bPoly cPoly
  ring

private lemma F2_elim (d : ℤ) :
    (1 - X) * F 2 d = delta d + X ^ 2 * F 1 (d - 1) + X * (1 - X) * F 1 d := by
  have h0 := F0_eq d
  have h2 := F2_eq d
  linear_combination (1 - X) * h2 + X * h0

private lemma F1_rec (d : ℤ) :
    aPoly * F 1 d - bPoly * F 1 (d + 1) - cPoly * F 1 (d - 1) =
      (1 - X + X ^ 2) * delta d + X * (1 - X) * delta (d + 1) := by
  have h1 := F1_eq d
  have h3 := F3_eq d
  have h20 := F2_elim d
  have h21 := F2_elim (d + 1)
  have hd1 : d + 1 - 1 = d := by omega
  rw [hd1] at h21
  unfold aPoly bPoly cPoly
  linear_combination (1 - X) ^ 2 * h1 + X * (1 - X) * h3 + X * (1 - X) * h21 + X ^ 2 * h20

-- Part 3: Construct T = 1/sqrt(E), S = T/(1-X), U, V and solve the recurrence for F 1 d

private lemma EPoly_unit : IsUnit EPoly := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff EPoly = 1 := by
    unfold EPoly
    simp
  rw [h]
  exact isUnit_one

private lemma omx_unit : IsUnit (1 - X : PowerSeries ℚ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

private noncomputable def invE : PowerSeries ℚ := (EPoly_unit.unit⁻¹ : (PowerSeries ℚ)ˣ)
private noncomputable def invOmx : PowerSeries ℚ := (omx_unit.unit⁻¹ : (PowerSeries ℚ)ˣ)

private lemma E_mul_invE : EPoly * invE = 1 := EPoly_unit.mul_val_inv
private lemma omx_mul_invOmx : (1 - X) * invOmx = 1 := omx_unit.mul_val_inv

private lemma invE_coeff_zero : PowerSeries.coeff 0 invE = 1 := by
  have h := congrArg (PowerSeries.coeff 0) E_mul_invE
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one] at h
  have hE : PowerSeries.constantCoeff EPoly = 1 := by unfold EPoly; simp
  rw [hE, one_mul] at h
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact h

private noncomputable def Tcoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (PowerSeries.coeff (n + 1) invE -
        ∑ k ∈ (Finset.Ioo 0 (n + 1)).attach, Tcoeff k.1 * Tcoeff (n + 1 - k.1)) / 2
termination_by n => n
decreasing_by
  · exact (Finset.mem_Ioo.mp k.2).2
  · have := Finset.mem_Ioo.mp k.2; omega

private noncomputable def Tser : PowerSeries ℚ := PowerSeries.mk Tcoeff

private lemma Tser_sq : Tser * Tser = invE := by
  ext n
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero =>
    simp [Tser, Tcoeff, invE_coeff_zero]
  | succ m =>
    have hsum : (∑ p ∈ HasAntidiagonal.antidiagonal (m + 1),
        PowerSeries.coeff p.1 Tser * PowerSeries.coeff p.2 Tser) =
        ∑ k ∈ range (m + 2), Tcoeff k * Tcoeff (m + 1 - k) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [HasAntidiagonal.mem_antidiagonal, mem_range] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
        exact Prod.ext heq (by omega)
      · intro k hk
        simp only [mem_range] at hk
        exact ⟨(k, m + 1 - k), HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
      · intro p hp
        simp only [HasAntidiagonal.mem_antidiagonal] at hp
        have h2 : p.2 = m + 1 - p.1 := by omega
        simp [Tser, h2]
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ']
    have hIoo : (∑ k ∈ range m, Tcoeff (k + 1) * Tcoeff (m + 1 - (k + 1))) =
        ∑ k ∈ Finset.Ioo 0 (m + 1), Tcoeff k * Tcoeff (m + 1 - k) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_range, Finset.mem_Ioo] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro k hk; simp only [Finset.mem_Ioo] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hIoo]
    have h0 : Tcoeff 0 = 1 := by simp [Tcoeff]
    have hsub0 : m + 1 - 0 = m + 1 := by omega
    have hsub1 : m + 1 - (m + 1) = 0 := by omega
    rw [hsub0, hsub1, h0]
    have hrec : Tcoeff (m + 1) =
        (PowerSeries.coeff (m + 1) invE -
          ∑ k ∈ Finset.Ioo 0 (m + 1), Tcoeff k * Tcoeff (m + 1 - k)) / 2 := by
      rw [Tcoeff]
      congr 2
      exact Finset.sum_attach (Finset.Ioo 0 (m + 1)) (fun k => Tcoeff k * Tcoeff (m + 1 - k))
    linarith

private lemma E_mul_T_sq : EPoly * Tser ^ 2 = 1 := by
  rw [sq, Tser_sq, E_mul_invE]

private noncomputable def Sser : PowerSeries ℚ := invOmx * Tser
private noncomputable def sqrtD : PowerSeries ℚ := (1 - X) * EPoly * Tser

private lemma S_mul_sqrtD : Sser * sqrtD = 1 := by
  unfold Sser sqrtD
  calc invOmx * Tser * ((1 - X) * EPoly * Tser)
      = ((1 - X) * invOmx) * (EPoly * Tser ^ 2) := by ring
    _ = 1 * 1 := by rw [omx_mul_invOmx, E_mul_T_sq]
    _ = 1 := one_mul 1

private lemma sqrtD_sq : sqrtD ^ 2 = DPoly := by
  unfold sqrtD DPoly
  calc ((1 - X) * EPoly * Tser) ^ 2
      = (1 - X) ^ 2 * EPoly * (EPoly * Tser ^ 2) := by ring
    _ = (1 - X) ^ 2 * EPoly * 1 := by rw [E_mul_T_sq]
    _ = (1 - X) ^ 2 * EPoly := mul_one _

private lemma a_sub_sqrtD_low : ∀ k < 6, PowerSeries.coeff k (aPoly - sqrtD) = 0 := by
  have hprod : (aPoly + sqrtD) * (aPoly - sqrtD) = 4 * X ^ 6 * (1 - X) ^ 2 := by
    have h1 : (aPoly + sqrtD) * (aPoly - sqrtD) = aPoly ^ 2 - sqrtD ^ 2 := by ring
    rw [h1, sqrtD_sq, D_eq_disc]
    unfold bPoly cPoly
    ring
  have hunit : IsUnit (aPoly + sqrtD) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have ha0 : PowerSeries.constantCoeff aPoly = 1 := by unfold aPoly; simp
    have hs0 : PowerSeries.constantCoeff sqrtD = 1 := by
      unfold sqrtD EPoly
      have ht0 : PowerSeries.constantCoeff Tser = 1 := by simp [Tser, Tcoeff]
      simp [ht0]
    rw [map_add, ha0, hs0]
    norm_num
  let uinv : PowerSeries ℚ := (hunit.unit⁻¹ : (PowerSeries ℚ)ˣ)
  have hdiv : aPoly - sqrtD = uinv * (4 * X ^ 6 * (1 - X) ^ 2) := by
    calc aPoly - sqrtD
        = 1 * (aPoly - sqrtD) := (one_mul _).symm
      _ = (uinv * (aPoly + sqrtD)) * (aPoly - sqrtD) := by
          rw [hunit.val_inv_mul]
      _ = uinv * ((aPoly + sqrtD) * (aPoly - sqrtD)) := mul_assoc _ _ _
      _ = uinv * (4 * X ^ 6 * (1 - X) ^ 2) := by rw [hprod]
  intro k hk
  rw [hdiv]
  have hrew : uinv * (4 * X ^ 6 * (1 - X) ^ 2) =
      X ^ 6 * (uinv * (4 * (1 - X) ^ 2)) := by ring
  rw [hrew, PowerSeries.coeff_X_pow_mul']
  rw [if_neg (by omega)]

private noncomputable def shiftPow (m : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => PowerSeries.coeff (n + m) f)

private lemma X_pow_mul_shiftPow (m : ℕ) (f : PowerSeries ℚ)
    (h : ∀ k < m, PowerSeries.coeff k f = 0) :
    X ^ m * shiftPow m f = f := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hmn : m ≤ n
  · rw [if_pos hmn]
    simp only [shiftPow, PowerSeries.coeff_mk]
    have : n - m + m = n := by omega
    rw [this]
  · rw [if_neg hmn]
    exact (h n (by omega)).symm

private noncomputable def User : PowerSeries ℚ :=
  shiftPow 2 (aPoly - sqrtD) * invOmx ^ 2 * PowerSeries.C (1 / 2 : ℚ)

private noncomputable def Vser : PowerSeries ℚ :=
  shiftPow 4 (aPoly - sqrtD) * PowerSeries.C (1 / 2 : ℚ)

private lemma two_b_U : 2 * bPoly * User = aPoly - sqrtD := by
  unfold bPoly User
  have hshift : X ^ 2 * shiftPow 2 (aPoly - sqrtD) = aPoly - sqrtD :=
    X_pow_mul_shiftPow 2 (aPoly - sqrtD) (fun k hk => a_sub_sqrtD_low k (by omega))
  have h2 : (2 : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    have : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := rfl
    rw [this, ← map_mul]; norm_num
  calc 2 * (X ^ 2 * (1 - X) ^ 2) * (shiftPow 2 (aPoly - sqrtD) * invOmx ^ 2 * PowerSeries.C (1 / 2 : ℚ))
      = (2 * PowerSeries.C (1 / 2 : ℚ)) * ((1 - X) * invOmx) ^ 2 * (X ^ 2 * shiftPow 2 (aPoly - sqrtD)) := by ring
    _ = 1 * 1 ^ 2 * (aPoly - sqrtD) := by rw [h2, omx_mul_invOmx, hshift]
    _ = aPoly - sqrtD := by ring

private lemma two_c_V : 2 * cPoly * Vser = aPoly - sqrtD := by
  unfold cPoly Vser
  have hshift : X ^ 4 * shiftPow 4 (aPoly - sqrtD) = aPoly - sqrtD :=
    X_pow_mul_shiftPow 4 (aPoly - sqrtD) (fun k hk => a_sub_sqrtD_low k (by omega))
  have h2 : (2 : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    have : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := rfl
    rw [this, ← map_mul]; norm_num
  calc 2 * X ^ 4 * (shiftPow 4 (aPoly - sqrtD) * PowerSeries.C (1 / 2 : ℚ))
      = (2 * PowerSeries.C (1 / 2 : ℚ)) * (X ^ 4 * shiftPow 4 (aPoly - sqrtD)) := by ring
    _ = 1 * (aPoly - sqrtD) := by rw [h2, hshift]
    _ = aPoly - sqrtD := one_mul _

private lemma bPoly_ne_zero : bPoly ≠ 0 := by
  intro h
  have h2 := congrArg (PowerSeries.coeff 2) h
  have hb : bPoly = X ^ 2 * (1 - 2 * X + X ^ 2) := by unfold bPoly; ring
  rw [hb, PowerSeries.coeff_X_pow_mul'] at h2
  simp at h2

private lemma cPoly_ne_zero : cPoly ≠ 0 := by
  intro h
  have h4 := congrArg (PowerSeries.coeff 4) h
  unfold cPoly at h4
  simp at h4

private lemma U_quad : bPoly * User ^ 2 - aPoly * User + cPoly = 0 := by
  have hmul : (4 * bPoly) * (bPoly * User ^ 2 - aPoly * User + cPoly) = 0 := by
    have h1 := two_b_U
    have hsq : sqrtD ^ 2 = aPoly ^ 2 - 4 * bPoly * cPoly := by rw [sqrtD_sq, D_eq_disc]
    linear_combination (2 * bPoly * User + aPoly - sqrtD) * h1 - 2 * aPoly * h1 + hsq
  have h4b : (4 * bPoly : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have h4 : (4 : PowerSeries ℚ) ≠ 0 := by
      intro h40
      have := congrArg (PowerSeries.coeff 0) h40
      have hc : (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) := rfl
      rw [hc] at this
      simp at this
    exact (mul_eq_zero.mp h0).elim h4 bPoly_ne_zero
  exact (mul_eq_zero.mp hmul).resolve_left h4b

private lemma V_quad : cPoly * Vser ^ 2 - aPoly * Vser + bPoly = 0 := by
  have hmul : (4 * cPoly) * (cPoly * Vser ^ 2 - aPoly * Vser + bPoly) = 0 := by
    have h1 := two_c_V
    have hsq : sqrtD ^ 2 = aPoly ^ 2 - 4 * bPoly * cPoly := by rw [sqrtD_sq, D_eq_disc]
    linear_combination (2 * cPoly * Vser + aPoly - sqrtD) * h1 - 2 * aPoly * h1 + hsq
  have h4c : (4 * cPoly : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have h4 : (4 : PowerSeries ℚ) ≠ 0 := by
      intro h40
      have := congrArg (PowerSeries.coeff 0) h40
      have hc : (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) := rfl
      rw [hc] at this
      simp at this
    exact (mul_eq_zero.mp h0).elim h4 cPoly_ne_zero
  exact (mul_eq_zero.mp hmul).resolve_left h4c

private noncomputable def gSer (d : ℤ) : PowerSeries ℚ :=
  if 0 ≤ d then Sser * User ^ d.toNat else Sser * Vser ^ (-d).toNat

private lemma gSer_rec (d : ℤ) :
    aPoly * gSer d - bPoly * gSer (d + 1) - cPoly * gSer (d - 1) = delta d := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [gSer, le_refl, ↓reduceIte, Int.toNat_zero, pow_zero, mul_one,
      zero_add, zero_le_one, Int.toNat_one, pow_one, zero_sub,
      show ¬ (0 : ℤ) ≤ -1 by omega, neg_neg, delta]
    have h2 : (2 : PowerSeries ℚ) * (aPoly * Sser - bPoly * (Sser * User) - cPoly * (Sser * Vser)) = 2 := by
      have hu := two_b_U
      have hv := two_c_V
      have hs := S_mul_sqrtD
      linear_combination -Sser * hu - Sser * hv + 2 * hs
    have h2ne : (2 : PowerSeries ℚ) ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.coeff 0) h0
      have hc : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := rfl
      rw [hc] at this; simp at this
    have hsub : (2 : PowerSeries ℚ) * (aPoly * Sser - bPoly * (Sser * User) - cPoly * (Sser * Vser) - 1) = 0 := by
      linear_combination h2
    have := (mul_eq_zero.mp hsub).resolve_left h2ne
    linear_combination this
  · simp only [delta, if_neg hd0]
    by_cases hpos : 0 < d
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = (k : ℤ) + 1 := ⟨(d - 1).toNat, by omega⟩
      have h1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
      have h2 : (0 : ℤ) ≤ (k : ℤ) + 1 + 1 := by omega
      have h3 : (0 : ℤ) ≤ (k : ℤ) + 1 - 1 := by omega
      simp only [gSer, if_pos h1, if_pos h2, if_pos h3]
      have t1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have t2 : ((k : ℤ) + 1 + 1).toNat = k + 2 := by omega
      have t3 : ((k : ℤ) + 1 - 1).toNat = k := by omega
      rw [t1, t2, t3]
      have hu := U_quad
      linear_combination -Sser * User ^ k * hu
    · have hneg : d < 0 := by omega
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = -((k : ℤ) + 1) := ⟨(-d - 1).toNat, by omega⟩
      have h1 : ¬ (0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
      have h3 : ¬ (0 : ℤ) ≤ -((k : ℤ) + 1) - 1 := by omega
      have t1 : (-(-((k : ℤ) + 1))).toNat = k + 1 := by omega
      have t3 : (-(-((k : ℤ) + 1) - 1)).toNat = k + 2 := by omega
      cases k with
      | zero =>
        have h2 : (0 : ℤ) ≤ -((0 : ℕ) + 1 : ℤ) + 1 := by omega
        simp only [gSer, if_neg h1, if_pos h2, if_neg h3, t1, t3]
        have t2 : (-((0 : ℕ) + 1 : ℤ) + 1).toNat = 0 := by omega
        rw [t2, pow_zero, mul_one]
        have hv := V_quad
        linear_combination -Sser * hv
      | succ k =>
        have h2 : ¬ (0 : ℤ) ≤ -(((k + 1 : ℕ) : ℤ) + 1) + 1 := by omega
        simp only [gSer, if_neg h1, if_neg h2, if_neg h3, t1, t3]
        have t2 : (-(-(((k + 1 : ℕ) : ℤ) + 1) + 1)).toNat = k + 1 := by omega
        rw [t2]
        have hv := V_quad
        linear_combination -Sser * Vser ^ (k + 1) * hv

private noncomputable def ySer (d : ℤ) : PowerSeries ℚ :=
  (1 - X + X ^ 2) * gSer d + X * (1 - X) * gSer (d + 1)

private lemma ySer_rec (d : ℤ) :
    aPoly * ySer d - bPoly * ySer (d + 1) - cPoly * ySer (d - 1) =
      (1 - X + X ^ 2) * delta d + X * (1 - X) * delta (d + 1) := by
  unfold ySer
  have h0 := gSer_rec d
  have h1 := gSer_rec (d + 1)
  have hd : d - 1 + 1 = d := by omega
  have hd2 : d + 1 - 1 = d := by omega
  rw [hd]
  rw [hd2] at h1
  linear_combination (1 - X + X ^ 2) * h0 + X * (1 - X) * h1

private lemma F1_eq_ySer (d : ℤ) : F 1 d = ySer d := by
  -- Strong induction on coefficient index n
  have hcoeff : ∀ n : ℕ, ∀ z : ℤ, PowerSeries.coeff n (F 1 z - ySer z) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z
      have hdiff : aPoly * (F 1 z - ySer z) =
          bPoly * (F 1 (z + 1) - ySer (z + 1)) + cPoly * (F 1 (z - 1) - ySer (z - 1)) := by
        have h1 := F1_rec z
        have h2 := ySer_rec z
        linear_combination h1 - h2
      have hc := congrArg (PowerSeries.coeff n) hdiff
      -- RHS has coeff n = 0 because bPoly = X^2*(1-X)^2 and cPoly = X^4 shift indices by >= 2
      have hb0 : PowerSeries.coeff n (bPoly * (F 1 (z + 1) - ySer (z + 1))) = 0 := by
        have hb_rew : bPoly * (F 1 (z + 1) - ySer (z + 1)) =
            X ^ 2 * ((1 - X) ^ 2 * (F 1 (z + 1) - ySer (z + 1))) := by unfold bPoly; ring
        rw [hb_rew, PowerSeries.coeff_X_pow_mul']
        split_ifs with h2n
        · rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hps := HasAntidiagonal.mem_antidiagonal.mp hp
          rw [ih p.2 (by omega) (z + 1), mul_zero]
        · rfl
      have hc0 : PowerSeries.coeff n (cPoly * (F 1 (z - 1) - ySer (z - 1))) = 0 := by
        unfold cPoly
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with h4n
        · exact ih (n - 4) (by omega) (z - 1)
        · rfl
      rw [map_add, hb0, hc0, add_zero] at hc
      -- LHS: aPoly = 1 + X * (-2 + X - 2*X^2 + 2*X^3)
      have ha_split : aPoly * (F 1 z - ySer z) =
          (F 1 z - ySer z) + X * ((-2 + X - 2 * X ^ 2 + 2 * X ^ 3) * (F 1 z - ySer z)) := by
        unfold aPoly; ring
      rw [ha_split, map_add] at hc
      have hshift0 : PowerSeries.coeff n
          (X * ((-2 + X - 2 * X ^ 2 + 2 * X ^ 3) * (F 1 z - ySer z))) = 0 := by
        cases n with
        | zero => simp
        | succ m =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hps := HasAntidiagonal.mem_antidiagonal.mp hp
          rw [ih p.2 (by omega) z, mul_zero]
      rw [hshift0, add_zero] at hc
      exact hc
  have h0 : F 1 d - ySer d = 0 := PowerSeries.ext fun n => by
    rw [hcoeff n d, map_zero]
  exact sub_eq_zero.mp h0

-- Part 4: Algebraic relation for A and differentiation to Mathar's 7th-order recurrence

private noncomputable def Aser : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (OMA.S_oeis_a164141.a164141 n : ℚ))

private lemma Aser_eq :
    Aser = 1 + 2 * X + X ^ 2 * (F 0 0 + F 1 0 + F 2 0 + F 3 0) := by
  ext n
  cases n with
  | zero =>
    simp [Aser, a164141_zero]
  | succ m =>
    cases m with
    | zero =>
      have h2 : (2 : PowerSeries ℚ) * X = PowerSeries.C (2 : ℚ) * X := rfl
      rw [h2]
      simp only [Aser, PowerSeries.coeff_mk, a164141_one, Nat.cast_ofNat, map_add,
        PowerSeries.coeff_one, Nat.one_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, mul_one, PowerSeries.coeff_X_pow_mul', show ¬ (2 ≤ 1) by omega, add_zero]
    | succ m =>
      have h2 : (2 : PowerSeries ℚ) * X = PowerSeries.C (2 : ℚ) * X := rfl
      rw [h2, map_add, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero, zero_add,
        PowerSeries.coeff_X_pow_mul']
      simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, Aser, F,
        map_add, PowerSeries.coeff_mk, a164141_add_two]
      push_cast
      ring

private lemma Aser_alg :
    2 * X * (1 - X) * Aser + (1 - 2 * X) = (1 - X + 2 * X ^ 2) * Tser := by
  have hFsum : (1 - X) ^ 2 * (F 0 0 + F 1 0 + F 2 0 + F 3 0) =
      (3 - 2 * X) + (1 - X) * F 1 0 + X * F 1 (-1) := by
    have h0 := F0_eq 0
    have h2 := F2_elim 0
    have h3 := F3_eq 0
    have hd0 : delta 0 = 1 := by simp [delta]
    rw [hd0] at h0 h2 h3
    have hsub : (0 : ℤ) - 1 = -1 := rfl
    rw [hsub] at h0 h2
    linear_combination (1 - X) * h0 + (1 - X) * h2 + (1 - X) * h3 + X * h2
  have hF10 : F 1 0 = (1 - X + X ^ 2) * Sser + X * (1 - X) * (Sser * User) := by
    rw [F1_eq_ySer 0]
    unfold ySer gSer
    simp
  have hF1m1 : F 1 (-1) = (1 - X + X ^ 2) * (Sser * Vser) + X * (1 - X) * Sser := by
    rw [F1_eq_ySer (-1)]
    unfold ySer gSer
    have hneg : ¬ (0 : ℤ) ≤ -1 := by omega
    simp [hneg]
  have hmul : (1 - X) * (2 * X * (1 - X) * Aser + (1 - 2 * X) - (1 - X + 2 * X ^ 2) * Tser) = 0 := by
    have hA := Aser_eq
    have hSU : 2 * X ^ 2 * (1 - X) ^ 2 * (Sser * User) = aPoly * Sser - 1 := by
      have hu := two_b_U
      have hs := S_mul_sqrtD
      unfold bPoly at hu
      linear_combination Sser * hu - hs
    have hSV : 2 * X ^ 4 * (Sser * Vser) = aPoly * Sser - 1 := by
      have hv := two_c_V
      have hs := S_mul_sqrtD
      unfold cPoly at hv
      linear_combination Sser * hv - hs
    have hST : (1 - X) * Sser = Tser := by
      unfold Sser
      rw [← mul_assoc, omx_mul_invOmx, one_mul]
    -- Multiply by X^2 first to clear denominators, then cancel X^2
    have hX2 : X ^ 2 * ((1 - X) * (2 * X * (1 - X) * Aser + (1 - 2 * X) - (1 - X + 2 * X ^ 2) * Tser)) = 0 := by
      unfold aPoly at hSU hSV
      linear_combination
        2 * X ^ 3 * (1 - X) ^ 2 * hA +
        2 * X ^ 5 * hFsum +
        2 * X ^ 5 * (1 - X) * hF10 +
        2 * X ^ 6 * hF1m1 +
        X ^ 4 * hSU +
        X ^ 2 * (1 - X + X ^ 2) * hSV +
        X ^ 2 * (1 - X) * (1 - X + 2 * X ^ 2) * hST
    have hX2ne : (X ^ 2 : PowerSeries ℚ) ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.coeff 2) h0
      simp at this
    exact (mul_eq_zero.mp hX2).resolve_left hX2ne
  have homx_ne : (1 - X : PowerSeries ℚ) ≠ 0 := omx_unit.ne_zero
  have hzero := (mul_eq_zero.mp hmul).resolve_left homx_ne
  linear_combination hzero

private lemma dX_eq : PowerSeries.derivative ℚ (PowerSeries.X : PowerSeries ℚ) = 1 :=
  PowerSeries.derivative_X

private lemma Aser_ode :
    (X - 4 * X ^ 2 + 8 * X ^ 3 - 14 * X ^ 4 + 19 * X ^ 5 - 22 * X ^ 6 + 20 * X ^ 7 - 8 * X ^ 8) *
      PowerSeries.derivative ℚ Aser +
    (1 - 5 * X + 7 * X ^ 2 - 15 * X ^ 3 + 36 * X ^ 4 - 40 * X ^ 5 + 32 * X ^ 6 - 16 * X ^ 7) *
      Aser +
    (-1 + X - X ^ 2 + 13 * X ^ 3 - 18 * X ^ 4 + 12 * X ^ 5 - 8 * X ^ 6) = 0 := by
  let R : PowerSeries ℚ := 1 - X + 2 * X ^ 2
  let H : PowerSeries ℚ := 2 * X * (1 - X) * Aser + (1 - 2 * X)
  have hH : H = R * Tser := Aser_alg
  have dmul : ∀ f g : PowerSeries ℚ,
      PowerSeries.derivative ℚ (f * g) =
        f * PowerSeries.derivative ℚ g + g * PowerSeries.derivative ℚ f :=
    fun f g => by simpa [smul_eq_mul] using Derivation.leibniz (PowerSeries.derivative ℚ) f g
  have d2 : PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 := by
    have : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
    rw [this, PowerSeries.derivative_C]
  have d4 : PowerSeries.derivative ℚ (4 : PowerSeries ℚ) = 0 := by
    have : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
    rw [this, PowerSeries.derivative_C]
  -- Differentiate E * T^2 = 1 -> 2 * E * T' = -E' * T
  have hET := congrArg (PowerSeries.derivative ℚ) E_mul_T_sq
  have hT_ode : 2 * EPoly * PowerSeries.derivative ℚ Tser + PowerSeries.derivative ℚ EPoly * Tser = 0 := by
    have h1 : PowerSeries.derivative ℚ (EPoly * Tser ^ 2) =
        Tser * (2 * EPoly * PowerSeries.derivative ℚ Tser + PowerSeries.derivative ℚ EPoly * Tser) := by
      rw [dmul, sq, dmul]
      ring
    rw [h1, PowerSeries.derivative_one] at hET
    have hTne : Tser ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.coeff 0) h0
      simp [Tser, Tcoeff] at this
    exact (mul_eq_zero.mp hET).resolve_left hTne
  -- Differentiate H = R * T -> 2 * E * R * H' - (2 * E * R' - E' * R) * H = 0
  have hH_ode : 2 * EPoly * R * PowerSeries.derivative ℚ H -
      (2 * EPoly * PowerSeries.derivative ℚ R - PowerSeries.derivative ℚ EPoly * R) * H = 0 := by
    have hdH : PowerSeries.derivative ℚ H =
        PowerSeries.derivative ℚ R * Tser + R * PowerSeries.derivative ℚ Tser := by
      rw [hH, dmul]
      ring
    linear_combination 2 * EPoly * R * hdH + R ^ 2 * hT_ode -
      (2 * EPoly * PowerSeries.derivative ℚ R - PowerSeries.derivative ℚ EPoly * R) * hH
  -- Compute derivatives of EPoly, R, and H explicitly
  have hdE : PowerSeries.derivative ℚ EPoly = -2 + 2 * X - 12 * X ^ 2 + 16 * X ^ 3 := by
    unfold EPoly
    simp [PowerSeries.derivative_X, d2, d4, map_add, map_sub]
    ring
  have hdR : PowerSeries.derivative ℚ R = -1 + 4 * X := by
    dsimp only [R]
    simp [PowerSeries.derivative_X, d2, map_add, map_sub]
    ring
  have hdH_A : PowerSeries.derivative ℚ H =
      (2 * X - 2 * X ^ 2) * PowerSeries.derivative ℚ Aser + (2 - 4 * X) * Aser - 2 := by
    have hH_rew : H = (2 * X - 2 * X ^ 2) * Aser + (1 - 2 * X) := by dsimp only [H]; ring
    rw [hH_rew, map_add, dmul]
    have hd1 : PowerSeries.derivative ℚ (2 * X - 2 * X ^ 2 : PowerSeries ℚ) = 2 - 4 * X := by
      simp [PowerSeries.derivative_X, d2, map_sub]
      ring
    have hd2 : PowerSeries.derivative ℚ (1 - 2 * X : PowerSeries ℚ) = -2 := by
      simp [PowerSeries.derivative_X, d2, map_sub]
    rw [hd1, hd2]
    ring
  rw [hdE, hdR, hdH_A] at hH_ode
  have h4 : (4 : PowerSeries ℚ) *
      ((X - 4 * X ^ 2 + 8 * X ^ 3 - 14 * X ^ 4 + 19 * X ^ 5 - 22 * X ^ 6 + 20 * X ^ 7 - 8 * X ^ 8) *
        PowerSeries.derivative ℚ Aser +
      (1 - 5 * X + 7 * X ^ 2 - 15 * X ^ 3 + 36 * X ^ 4 - 40 * X ^ 5 + 32 * X ^ 6 - 16 * X ^ 7) *
        Aser +
      (-1 + X - X ^ 2 + 13 * X ^ 3 - 18 * X ^ 4 + 12 * X ^ 5 - 8 * X ^ 6)) = 0 := by
    dsimp only [EPoly, R, H] at hH_ode
    linear_combination hH_ode
  have h4ne : (4 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    have hc : (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) := rfl
    rw [hc] at this; simp at this
  exact (mul_eq_zero.mp h4).resolve_left h4ne

private lemma coeff_X_pow_mul_deriv (k n : ℕ) (hk : k ≤ n) (hk1 : 1 ≤ k) :
    PowerSeries.coeff n (X ^ k * PowerSeries.derivative ℚ Aser) =
      ((n + 1 - k : ℕ) : ℚ) * (OMA.S_oeis_a164141.a164141 (n + 1 - k) : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul', if_pos hk, PowerSeries.coeff_derivative]
  have hsub : n - k + 1 = n + 1 - k := by omega
  have hcast : ((n - k : ℕ) : ℚ) + 1 = ((n + 1 - k : ℕ) : ℚ) := by exact_mod_cast hsub
  rw [hsub]
  simp only [Aser, PowerSeries.coeff_mk, hcast]
  ring

private lemma coeff_X_pow_mul_A (k n : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff n (X ^ k * Aser) = (OMA.S_oeis_a164141.a164141 (n - k) : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul', if_pos hk]
  simp [Aser]

end OMA.S_oeis_a164141_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a164141.main := by
  intro n hn
  have hode := congrArg (PowerSeries.coeff n) OMA.S_oeis_a164141_Proof.Aser_ode
  rw [map_zero] at hode
  -- Expand coeff n of each polynomial term
  have hconst : PowerSeries.coeff n
      (-1 + PowerSeries.X - PowerSeries.X ^ 2 + 13 * PowerSeries.X ^ 3 -
        18 * PowerSeries.X ^ 4 + 12 * PowerSeries.X ^ 5 - 8 * PowerSeries.X ^ 6 : PowerSeries ℚ) = 0 := by
    have hrew : (-1 + PowerSeries.X - PowerSeries.X ^ 2 + 13 * PowerSeries.X ^ 3 -
        18 * PowerSeries.X ^ 4 + 12 * PowerSeries.X ^ 5 - 8 * PowerSeries.X ^ 6 : PowerSeries ℚ) =
        PowerSeries.C (-1 : ℚ) * PowerSeries.X ^ 0 + PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 1 +
        PowerSeries.C (-1 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (13 : ℚ) * PowerSeries.X ^ 3 +
        PowerSeries.C (-18 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (12 : ℚ) * PowerSeries.X ^ 5 +
        PowerSeries.C (-8 : ℚ) * PowerSeries.X ^ 6 := by
      have h1 : (13 : PowerSeries ℚ) = PowerSeries.C 13 := rfl
      have h2 : (18 : PowerSeries ℚ) = PowerSeries.C 18 := rfl
      have h3 : (12 : PowerSeries ℚ) = PowerSeries.C 12 := rfl
      have h4 : (8 : PowerSeries ℚ) = PowerSeries.C 8 := rfl
      simp [map_neg, h1, h2, h3, h4]; ring
    rw [hrew]
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    simp [h0, h1, h2, h3, h4, h5, h6]
  have h1_rew : (PowerSeries.X - 4 * PowerSeries.X ^ 2 + 8 * PowerSeries.X ^ 3 -
      14 * PowerSeries.X ^ 4 + 19 * PowerSeries.X ^ 5 - 22 * PowerSeries.X ^ 6 +
      20 * PowerSeries.X ^ 7 - 8 * PowerSeries.X ^ 8 : PowerSeries ℚ) *
      PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser =
      PowerSeries.C (1 : ℚ) * (PowerSeries.X ^ 1 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (-4 : ℚ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (8 : ℚ) * (PowerSeries.X ^ 3 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (-14 : ℚ) * (PowerSeries.X ^ 4 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (19 : ℚ) * (PowerSeries.X ^ 5 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (-22 : ℚ) * (PowerSeries.X ^ 6 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (20 : ℚ) * (PowerSeries.X ^ 7 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (-8 : ℚ) * (PowerSeries.X ^ 8 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) := by
    have c4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
    have c8 : (8 : PowerSeries ℚ) = PowerSeries.C 8 := rfl
    have c14 : (14 : PowerSeries ℚ) = PowerSeries.C 14 := rfl
    have c19 : (19 : PowerSeries ℚ) = PowerSeries.C 19 := rfl
    have c22 : (22 : PowerSeries ℚ) = PowerSeries.C 22 := rfl
    have c20 : (20 : PowerSeries ℚ) = PowerSeries.C 20 := rfl
    simp only [map_neg, map_one, ← c4, ← c8, ← c14, ← c19, ← c22, ← c20]
    ring
  have h2_rew : (1 - 5 * PowerSeries.X + 7 * PowerSeries.X ^ 2 - 15 * PowerSeries.X ^ 3 +
      36 * PowerSeries.X ^ 4 - 40 * PowerSeries.X ^ 5 + 32 * PowerSeries.X ^ 6 -
      16 * PowerSeries.X ^ 7 : PowerSeries ℚ) * OMA.S_oeis_a164141_Proof.Aser =
      PowerSeries.C (1 : ℚ) * (PowerSeries.X ^ 0 * OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (-5 : ℚ) * (PowerSeries.X ^ 1 * OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (7 : ℚ) * (PowerSeries.X ^ 2 * OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (-15 : ℚ) * (PowerSeries.X ^ 3 * OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (36 : ℚ) * (PowerSeries.X ^ 4 * OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (-40 : ℚ) * (PowerSeries.X ^ 5 * OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (32 : ℚ) * (PowerSeries.X ^ 6 * OMA.S_oeis_a164141_Proof.Aser) +
      PowerSeries.C (-16 : ℚ) * (PowerSeries.X ^ 7 * OMA.S_oeis_a164141_Proof.Aser) := by
    have c5 : (5 : PowerSeries ℚ) = PowerSeries.C 5 := rfl
    have c7 : (7 : PowerSeries ℚ) = PowerSeries.C 7 := rfl
    have c15 : (15 : PowerSeries ℚ) = PowerSeries.C 15 := rfl
    have c36 : (36 : PowerSeries ℚ) = PowerSeries.C 36 := rfl
    have c40 : (40 : PowerSeries ℚ) = PowerSeries.C 40 := rfl
    have c32 : (32 : PowerSeries ℚ) = PowerSeries.C 32 := rfl
    have c16 : (16 : PowerSeries ℚ) = PowerSeries.C 16 := rfl
    simp only [map_neg, map_one, ← c5, ← c7, ← c15, ← c36, ← c40, ← c32, ← c16]
    ring
  rw [map_add, map_add, hconst, add_zero, h1_rew, h2_rew] at hode
  simp only [map_add, PowerSeries.coeff_C_mul] at hode
  have hd8 : PowerSeries.coeff n (PowerSeries.X ^ 8 * PowerSeries.derivative ℚ OMA.S_oeis_a164141_Proof.Aser) =
      ((n - 7 : ℕ) : ℚ) * (OMA.S_oeis_a164141.a164141 (n - 7) : ℚ) := by
    by_cases h8 : 8 ≤ n
    · have := OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_deriv 8 n h8 (by omega)
      have hsub : n + 1 - 8 = n - 7 := by omega
      rw [hsub] at this; exact this
    · have hn7 : n = 7 := by omega
      subst hn7
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
      simp
  rw [OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_deriv 1 n (by omega) (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_deriv 2 n (by omega) (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_deriv 3 n (by omega) (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_deriv 4 n (by omega) (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_deriv 5 n (by omega) (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_deriv 6 n (by omega) (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_deriv 7 n (by omega) (by omega),
      hd8,
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_A 0 n (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_A 1 n (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_A 2 n (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_A 3 n (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_A 4 n (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_A 5 n (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_A 6 n (by omega),
      OMA.S_oeis_a164141_Proof.coeff_X_pow_mul_A 7 n (by omega)] at hode
  have s0 : n + 1 - 1 = n := by omega
  have s1 : n + 1 - 2 = n - 1 := by omega
  have s2 : n + 1 - 3 = n - 2 := by omega
  have s3 : n + 1 - 4 = n - 3 := by omega
  have s4 : n + 1 - 5 = n - 4 := by omega
  have s5 : n + 1 - 6 = n - 5 := by omega
  have s6 : n + 1 - 7 = n - 6 := by omega
  rw [s0, s1, s2, s3, s4, s5, s6, Nat.sub_zero] at hode
  have c1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have c3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have c4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
  have c5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
  have c6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
  have c7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by rw [Nat.cast_sub (by omega)]; simp
  rw [c1, c2, c3, c4, c5, c6, c7] at hode
  unfold OMA.S_oeis_a164141.a164141Z
  have hq : (((n : ℤ) + 1) * (OMA.S_oeis_a164141.a164141 n : ℤ)
      + (-(4 * (n : ℤ)) - 1) * (OMA.S_oeis_a164141.a164141 (n - 1) : ℤ)
      + (8 * (n : ℤ) - 9) * (OMA.S_oeis_a164141.a164141 (n - 2) : ℤ)
      + (-(14 * (n : ℤ)) + 27) * (OMA.S_oeis_a164141.a164141 (n - 3) : ℤ)
      + (19 * (n : ℤ) - 40) * (OMA.S_oeis_a164141.a164141 (n - 4) : ℤ)
      + 2 * (-(11 * (n : ℤ)) + 35) * (OMA.S_oeis_a164141.a164141 (n - 5) : ℤ)
      + 4 * (5 * (n : ℤ) - 22) * (OMA.S_oeis_a164141.a164141 (n - 6) : ℤ)
      + 8 * (-(n : ℤ) + 5) * (OMA.S_oeis_a164141.a164141 (n - 7) : ℤ) : ℚ) = 0 := by
    push_cast
    linear_combination hode
  exact_mod_cast hq
