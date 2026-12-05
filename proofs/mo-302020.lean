import OMAStatements.S_mo_302020

open scoped DirectSum

namespace OMA.P_mo_302020

open OMA.S_mo_302020

private lemma graded_pow_mem {A : Type*} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
    {x : A} {d : ℕ} (hx : x ∈ 𝒜 d) (k : ℕ) : x ^ k ∈ 𝒜 (k * d) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact SetLike.one_mem_graded 𝒜
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact SetLike.mul_mem_graded ih hx

private lemma coeff_mul_X_pow_lt {p : Polynomial ℤ} {n k : ℕ} (hk : k < n) :
    (p * Polynomial.X ^ n).coeff k = 0 := by
  rw [Polynomial.coeff_mul_X_pow', if_neg (Nat.not_le.mpr hk)]

private lemma muClass_pow_eq_iff (h s : ℕ) (hs : s ≤ h) (c : ℤ) :
    (c : CPnCohomology h) * muClass h ^ s = muClass h ^ s ↔ c = 1 := by
  constructor
  · intro hc
    have hdiff : ((c : CPnCohomology h) - 1) * muClass h ^ s = 0 := by
      rw [sub_mul, one_mul, hc, sub_self]
    have hmem :
        Polynomial.C (c - 1) * (Polynomial.X : Polynomial ℤ) ^ s ∈
          Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, ← muClass]
      have hC : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)})
          (Polynomial.C (c - 1)) = (c : CPnCohomology h) - 1 := by
        have hcast := eq_intCast
          ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)})).comp
            Polynomial.C)
          (c - 1)
        simpa only [RingHom.coe_comp, Function.comp_apply, Int.cast_sub, Int.cast_one] using hcast
      rw [hC, hdiff]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff s) hq
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, mul_comm _ q,
      coeff_mul_X_pow_lt (Nat.lt_succ_of_le hs)] at hcoeff
    exact sub_eq_zero.mp hcoeff
  · rintro rfl
    rw [Int.cast_one, one_mul]

private lemma leray_hirsch_homog_coeff
    {H_B H_E : Type*} [CommRing H_B] [CommRing H_E]
    (B_deg : ℕ → AddSubgroup H_B) [GradedRing B_deg]
    (E_deg : ℕ → AddSubgroup H_E) [GradedRing E_deg]
    (h : ℕ) (π_star : H_B →+* H_E)
    (hπ : ∀ (d : ℕ) (α : H_B), α ∈ B_deg d → π_star α ∈ E_deg d)
    (χ : H_E) (hχ : χ ∈ E_deg 2)
    (hLH : ∀ ϑ : H_E, ∃! α : Fin (h + 1) → H_B, ϑ = ∑ k : Fin (h + 1), π_star (α k) * χ ^ k.1)
    {m : ℕ} {ϑ : H_E} (hϑ : ϑ ∈ E_deg m)
    {α : Fin (h + 1) → H_B} (hα : ϑ = ∑ k : Fin (h + 1), π_star (α k) * χ ^ k.1) :
    ∀ k : Fin (h + 1), (2 * k.1 ≤ m → α k ∈ B_deg (m - 2 * k.1)) ∧ (m < 2 * k.1 → α k = 0) := by
  classical
  let α' : Fin (h + 1) → H_B := fun k =>
    if 2 * k.1 ≤ m then (DirectSum.decompose B_deg (α k) (m - 2 * k.1) : H_B) else 0
  have hproj_ϑ : GradedRing.proj E_deg m ϑ = ϑ := by
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same E_deg hϑ]
  have hproj_term :
      ∀ (k : Fin (h + 1)) (d : ℕ) (b : B_deg d),
        GradedRing.proj E_deg m (π_star (b : H_B) * χ ^ k.1) =
          if d + 2 * k.1 = m then π_star (b : H_B) * χ ^ k.1 else 0 := by
    intro k d b
    have hmem : π_star (b : H_B) * χ ^ k.1 ∈ E_deg (d + 2 * k.1) := by
      rw [show d + 2 * k.1 = d + k.1 * 2 by ring]
      exact SetLike.mul_mem_graded (hπ d b b.2) (graded_pow_mem E_deg hχ k.1)
    rw [GradedRing.proj_apply]
    split_ifs with hd
    · subst hd
      exact DirectSum.decompose_of_mem_same E_deg hmem
    · rw [DirectSum.decompose_of_mem_ne E_deg hmem hd]
  have hϑ' : ϑ = ∑ k : Fin (h + 1), π_star (α' k) * χ ^ k.1 := by
    rw [← hproj_ϑ, hα, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    let dec := DirectSum.decompose B_deg (α k)
    have hdec : α k = ∑ d ∈ dec.support, (dec d : H_B) :=
      (DirectSum.sum_support_decompose B_deg (α k)).symm
    nth_rw 1 [hdec]
    rw [map_sum, Finset.sum_mul, map_sum]
    have hinner :
        (∑ d ∈ dec.support, GradedRing.proj E_deg m (π_star (dec d : H_B) * χ ^ k.1)) =
          ∑ d ∈ dec.support,
            if d + 2 * k.1 = m then π_star (dec d : H_B) * χ ^ k.1 else 0 :=
      Finset.sum_congr rfl fun d _ => hproj_term k d (dec d)
    rw [hinner]
    by_cases hk : 2 * k.1 ≤ m
    · simp only [α', if_pos hk]
      by_cases hmem : m - 2 * k.1 ∈ dec.support
      · rw [Finset.sum_eq_single (m - 2 * k.1)]
        · rw [if_pos (Nat.sub_add_cancel hk)]
        · intro d _ hdne
          rw [if_neg (fun hdm => hdne (by omega))]
        · intro hnot
          exact (hnot hmem).elim
      · have hzero : (dec (m - 2 * k.1) : H_B) = 0 := by
          have : dec (m - 2 * k.1) = 0 := DFinsupp.notMem_support_iff.mp hmem
          simp [this]
        rw [hzero, map_zero, zero_mul]
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [if_neg (fun hdm => hmem (by rw [show m - 2 * k.1 = d by omega]; exact hd))]
    · simp only [α', if_neg hk, map_zero, zero_mul]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg (fun hdm => hk (by omega))]
  obtain ⟨α₀, _, huniq⟩ := hLH ϑ
  have heq : α = α' := (huniq α hα).trans (huniq α' hϑ').symm
  intro k
  rw [heq]
  constructor
  · intro hk
    simp only [α', if_pos hk]
    exact (DirectSum.decompose B_deg (α k) (m - 2 * k.1)).2
  · intro hk
    simp only [α', if_neg (Nat.not_le.mpr hk)]

private lemma part1_characterization
    {H_B H_E : Type*} [CommRing H_B] [CommRing H_E]
    (B_deg : ℕ → AddSubgroup H_B) [GradedRing B_deg]
    (E_deg : ℕ → AddSubgroup H_E) [GradedRing E_deg]
    (h : ℕ) (s : ℕ) (π_star : H_B →+* H_E) (χ : H_E) (i_star : H_E →+* CPnCohomology h)
    (_hs1 : 1 ≤ s) (hsh : s ≤ h)
    (hLH_all : IsLerayHirsch h H_B B_deg H_E E_deg π_star χ i_star) :
    (∀ ϑ : H_E, ϑ ∈ E_deg (2 * s) → i_star ϑ = muClass h ^ s → ϑ = χ ^ s) ↔
      ∀ j ∈ Finset.Icc 1 s, Subsingleton (B_deg (2 * j)) := by
  rcases hLH_all with ⟨hB0, hπ, hχ, hLH, hiχ, hiπ⟩
  let sFin : Fin (h + 1) := ⟨s, Nat.lt_succ_of_le hsh⟩
  constructor
  · intro hforall j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨fun ⟨β₁, hβ₁⟩ ⟨β₂, hβ₂⟩ => Subtype.ext ?_⟩
    dsimp only
    suffices hzero : ∀ β : H_B, β ∈ B_deg (2 * j) → β = 0 by
      rw [hzero β₁ hβ₁, hzero β₂ hβ₂]
    intro β hβ
    let ϑ : H_E := χ ^ s + π_star β * χ ^ (s - j)
    have hϑ_mem : ϑ ∈ E_deg (2 * s) := by
      refine AddSubgroup.add_mem _ ?_ ?_
      · rw [show 2 * s = s * 2 by ring]
        exact graded_pow_mem E_deg hχ s
      · rw [show 2 * s = 2 * j + (s - j) * 2 by omega]
        exact SetLike.mul_mem_graded (hπ (2 * j) β hβ) (graded_pow_mem E_deg hχ (s - j))
    have hiϑ : i_star ϑ = muClass h ^ s := by
      simp only [ϑ, map_add, map_mul, map_pow, hiχ]
      rw [hiπ (2 * j) β (by omega) hβ, zero_mul, add_zero]
    have hϑeq : ϑ = χ ^ s := hforall ϑ hϑ_mem hiϑ
    have hterm0 : π_star β * χ ^ (s - j) = 0 := by
      have := congrArg (fun x => x - χ ^ s) hϑeq
      simpa only [ϑ, add_sub_cancel_left, sub_self] using this
    let k₀ : Fin (h + 1) := ⟨s - j, by omega⟩
    let α₁ : Fin (h + 1) → H_B := fun k => if k = k₀ then β else 0
    have hsum1 : (0 : H_E) = ∑ k : Fin (h + 1), π_star (α₁ k) * χ ^ k.1 := by
      rw [Finset.sum_eq_single k₀]
      · simp only [α₁, ↓reduceIte, k₀, hterm0]
      · intro k _ hk
        simp only [α₁, if_neg hk, map_zero, zero_mul]
      · intro hk
        exact (hk (Finset.mem_univ k₀)).elim
    have hsum2 : (0 : H_E) = ∑ k : Fin (h + 1), π_star ((0 : Fin (h + 1) → H_B) k) * χ ^ k.1 := by
      simp
    obtain ⟨_, _, huniq⟩ := hLH 0
    have heq := (huniq α₁ hsum1).trans (huniq 0 hsum2).symm
    simpa [α₁] using congrFun heq k₀
  · intro hsub ϑ hϑ hiϑ
    obtain ⟨α, hα, _⟩ := hLH ϑ
    have hcoeff := leray_hirsch_homog_coeff B_deg E_deg h π_star hπ χ hχ hLH hϑ hα
    have hα_s : ∃ c : ℤ, α sFin = (c : H_B) := by
      apply hB0
      have := (hcoeff sFin).1 (by simp [sFin])
      simpa [sFin] using this
    obtain ⟨c, hc⟩ := hα_s
    have hzero_other : ∀ k : Fin (h + 1), k ≠ sFin → α k = 0 := by
      intro k hk
      by_cases hk_le : k.1 ≤ s
      · have hk_lt : k.1 < s := lt_of_le_of_ne hk_le (fun hks => hk (Fin.ext hks))
        let j : ℕ := s - k.1
        have hj : j ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have : Subsingleton (B_deg (2 * j)) := hsub j hj
        have hmem : α k ∈ B_deg (2 * j) := by
          have := (hcoeff k).1 (by omega)
          rwa [show 2 * s - 2 * k.1 = 2 * j by omega] at this
        have := Subsingleton.elim (⟨α k, hmem⟩ : B_deg (2 * j)) 0
        exact congrArg Subtype.val this
      · exact (hcoeff k).2 (by omega)
    have hsum : ∑ k : Fin (h + 1), π_star (α k) * χ ^ k.1 = π_star (α sFin) * χ ^ s := by
      refine Finset.sum_eq_single sFin (fun k _ hk => ?_) (fun hk => (hk (Finset.mem_univ sFin)).elim)
      rw [hzero_other k hk, map_zero, zero_mul]
    have hϑ_simp : ϑ = π_star (α sFin) * χ ^ s := hα.trans hsum
    have hc1 : c = 1 := by
      have h1 : (c : CPnCohomology h) * muClass h ^ s = muClass h ^ s := by
        calc
          (c : CPnCohomology h) * muClass h ^ s = i_star (π_star (c : H_B) * χ ^ s) := by
            simp [hiχ]
          _ = i_star ϑ := by rw [hϑ_simp, hc]
          _ = muClass h ^ s := hiϑ
      exact (muClass_pow_eq_iff h s hsh c).mp h1
    rw [hϑ_simp, hc, hc1, Int.cast_one, map_one, one_mul]

section Counterexample

private def dualDeg : ℕ → AddSubgroup (DualNumber ℤ)
  | 0 =>
    { carrier := {x | x.snd = 0}
      zero_mem' := rfl
      add_mem' := fun hx hy => by dsimp at hx hy ⊢; simp [hx, hy]
      neg_mem' := fun hx => by dsimp at hx ⊢; simp [hx] }
  | 2 =>
    { carrier := {x | x.fst = 0}
      zero_mem' := rfl
      add_mem' := fun hx hy => by dsimp at hx hy ⊢; simp [hx, hy]
      neg_mem' := fun hx => by dsimp at hx ⊢; simp [hx] }
  | _ + 1 => ⊥

private lemma mem_dualDeg_zero (x : DualNumber ℤ) : x ∈ dualDeg 0 ↔ x.snd = 0 := Iff.rfl

private lemma mem_dualDeg_two (x : DualNumber ℤ) : x ∈ dualDeg 2 ↔ x.fst = 0 := Iff.rfl

private lemma mem_dualDeg_ne {m : ℕ} (hm0 : m ≠ 0) (hm2 : m ≠ 2) (x : DualNumber ℤ) :
    x ∈ dualDeg m ↔ x = 0 := by
  cases m with
  | zero => exact (hm0 rfl).elim
  | succ m =>
    cases m with
    | zero => exact Iff.rfl
    | succ m =>
      cases m with
      | zero => exact (hm2 rfl).elim
      | succ m => exact Iff.rfl

private def dualDecompose : DualNumber ℤ →+ ⨁ m : ℕ, dualDeg m where
  toFun x :=
    DirectSum.of (fun m => dualDeg m) 0 ⟨TrivSqZeroExt.inl x.fst, by simp [mem_dualDeg_zero]⟩ +
      DirectSum.of (fun m => dualDeg m) 2 ⟨TrivSqZeroExt.inr x.snd, by simp [mem_dualDeg_two]⟩
  map_zero' := by
    simp only [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, TrivSqZeroExt.inl_zero,
      TrivSqZeroExt.inr_zero]
    have hz0 : (⟨0, by simp⟩ : dualDeg 0) = 0 := rfl
    have hz2 : (⟨0, by simp⟩ : dualDeg 2) = 0 := rfl
    rw [hz0, hz2, map_zero, map_zero, add_zero]
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
    have h0 :
        (⟨TrivSqZeroExt.inl (x.fst + y.fst), by simp [mem_dualDeg_zero]⟩ : dualDeg 0) =
          ⟨TrivSqZeroExt.inl x.fst, by simp [mem_dualDeg_zero]⟩ +
            ⟨TrivSqZeroExt.inl y.fst, by simp [mem_dualDeg_zero]⟩ := by
      ext <;> simp
    have h2 :
        (⟨TrivSqZeroExt.inr (x.snd + y.snd), by simp [mem_dualDeg_two]⟩ : dualDeg 2) =
          ⟨TrivSqZeroExt.inr x.snd, by simp [mem_dualDeg_two]⟩ +
            ⟨TrivSqZeroExt.inr y.snd, by simp [mem_dualDeg_two]⟩ := by
      ext <;> simp
    rw [h0, h2, map_add, map_add]
    abel

private lemma dualGradedRing_nonempty : Nonempty (GradedRing dualDeg) :=
  ⟨{ one_mem := by simp [mem_dualDeg_zero]
     mul_mem := fun {i j a b} ha hb => by
       by_cases hi0 : i = 0
       · subst hi0
         rw [mem_dualDeg_zero] at ha
         by_cases hj0 : j = 0
         · subst hj0
           rw [mem_dualDeg_zero] at hb ⊢
           simp [ha, hb]
         · by_cases hj2 : j = 2
           · subst hj2
             rw [mem_dualDeg_two] at hb ⊢
             simp [hb]
           · rw [mem_dualDeg_ne hj0 hj2] at hb
             simp [hb]
       · by_cases hi2 : i = 2
         · subst hi2
           rw [mem_dualDeg_two] at ha
           by_cases hj0 : j = 0
           · subst hj0
             rw [mem_dualDeg_zero] at hb
             rw [add_zero, mem_dualDeg_two]
             simp [ha]
           · by_cases hj2 : j = 2
             · subst hj2
               rw [mem_dualDeg_two] at hb
               rw [mem_dualDeg_ne (by decide) (by decide)]
               ext <;> simp [ha, hb]
             · rw [mem_dualDeg_ne hj0 hj2] at hb
               simp [hb]
         · rw [mem_dualDeg_ne hi0 hi2] at ha
           simp [ha]
     decompose' := dualDecompose
     left_inv := fun x => by
       change DirectSum.coeAddMonoidHom dualDeg (dualDecompose x) = x
       dsimp only [dualDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
       rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
       ext <;> simp
     right_inv := fun d => by
       induction d using DirectSum.induction_on with
       | zero => simp
       | of m y =>
         rcases y with ⟨y, hy⟩
         change dualDecompose ((DirectSum.coeAddMonoidHom dualDeg) (DirectSum.of _ m ⟨y, hy⟩)) =
           DirectSum.of _ m ⟨y, hy⟩
         rw [DirectSum.coeAddMonoidHom_of]
         dsimp only [dualDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
         by_cases hm0 : m = 0
         · subst hm0
           rw [mem_dualDeg_zero] at hy
           have hy_eq : (⟨TrivSqZeroExt.inl y.fst, by simp [mem_dualDeg_zero]⟩ : dualDeg 0) =
               ⟨y, hy⟩ := by
             ext <;> simp [hy]
           have hy_zero : (⟨TrivSqZeroExt.inr y.snd, by simp [mem_dualDeg_two]⟩ : dualDeg 2) = 0 := by
             ext <;> simp [hy]
           rw [hy_eq, hy_zero, map_zero, add_zero]
         · by_cases hm2 : m = 2
           · subst hm2
             rw [mem_dualDeg_two] at hy
             have hy_zero : (⟨TrivSqZeroExt.inl y.fst, by simp [mem_dualDeg_zero]⟩ : dualDeg 0) = 0 := by
               ext <;> simp [hy]
             have hy_eq : (⟨TrivSqZeroExt.inr y.snd, by simp [mem_dualDeg_two]⟩ : dualDeg 2) =
                 ⟨y, hy⟩ := by
               ext <;> simp [hy]
             rw [hy_zero, hy_eq, map_zero, zero_add]
           · rw [mem_dualDeg_ne hm0 hm2] at hy
             subst hy
             have hz : (⟨0, by rw [mem_dualDeg_ne hm0 hm2]⟩ : dualDeg m) = 0 := rfl
             have h0 : (⟨TrivSqZeroExt.inl (0 : ℤ), by simp⟩ : dualDeg 0) = 0 := by
               ext <;> simp
             have h2 : (⟨TrivSqZeroExt.inr (0 : ℤ), by simp⟩ : dualDeg 2) = 0 := by
               ext <;> simp
             simp only [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
             rw [h0, h2, hz, map_zero, map_zero, map_zero, add_zero]
       | add d₁ d₂ ih₁ ih₂ =>
         simp only [map_add] at ih₁ ih₂ ⊢
         rw [ih₁, ih₂] }⟩

private noncomputable def coeffCP (h : ℕ) : CPnCohomology h →+ (ℕ → ℤ) :=
  QuotientAddGroup.lift (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)}).toAddSubgroup
    { toFun := fun p k => if k ≤ h then p.coeff k else 0
      map_zero' := by ext k; simp
      map_add' := fun p q => by
        ext k
        by_cases hk : k ≤ h <;> simp [hk] }
    (fun p hp => by
      ext k
      by_cases hk : k ≤ h
      · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hk, Pi.zero_apply]
        have hp' : p ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)} := hp
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp'
        rw [hq, mul_comm, coeff_mul_X_pow_lt (Nat.lt_succ_of_le hk)]
      · simp [hk])

private lemma coeffCP_mk (h : ℕ) (p : Polynomial ℤ) (k : ℕ) :
    coeffCP h (Ideal.Quotient.mk _ p) k = if k ≤ h then p.coeff k else 0 :=
  rfl

private lemma poly_sum_range_lt (r : Polynomial ℤ) {n : ℕ} (hr : r.natDegree < n) :
    r = ∑ k ∈ Finset.range n, Polynomial.C (r.coeff k) * Polynomial.X ^ k := by
  nth_rw 1 [r.as_sum_range_C_mul_X_pow]
  refine Finset.sum_subset (Finset.range_mono hr) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, zero_mul]

private lemma mk_C_eq_intCast (h : ℕ) (c : ℤ) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)}) (Polynomial.C c) =
      (c : CPnCohomology h) :=
  eq_intCast
    ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)})).comp
      Polynomial.C)
    c

private lemma cp_eq_sum_coeffCP (h : ℕ) (u : CPnCohomology h) :
    u = ∑ k : Fin (h + 1), (coeffCP h u k.1 : CPnCohomology h) * muClass h ^ k.1 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  let q : Polynomial ℤ := Polynomial.X ^ (h + 1)
  have hmonic : q.Monic := Polynomial.monic_X_pow (h + 1)
  have hq1 : q ≠ 1 := fun h1 => by
    have hdeg := congrArg Polynomial.natDegree h1
    simp [q] at hdeg
  obtain ⟨r, hr⟩ : ∃ r : Polynomial ℤ, r = p %ₘ q := ⟨p %ₘ q, rfl⟩
  have hpr : Ideal.Quotient.mk (Ideal.span {q}) p = Ideal.Quotient.mk (Ideal.span {q}) r := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨p /ₘ q, ?_⟩
    have hdiv := Polynomial.modByMonic_add_div p q
    rw [← hr] at hdiv
    nth_rw 1 [← hdiv]
    rw [add_sub_cancel_left]
  have hr_deg : r.natDegree < h + 1 := by
    have := Polynomial.natDegree_modByMonic_lt p hmonic hq1
    rw [← hr] at this
    simpa only [q, Polynomial.natDegree_X_pow] using this
  have hr_sum : r = ∑ k ∈ Finset.range (h + 1), Polynomial.C (r.coeff k) * Polynomial.X ^ k :=
    poly_sum_range_lt r hr_deg
  have hcoeff_eq : ∀ k : Fin (h + 1),
      coeffCP h (Ideal.Quotient.mk (Ideal.span {q}) p) k.1 = r.coeff k.1 := fun k => by
    rw [hpr, coeffCP_mk, if_pos (Nat.le_of_lt_succ k.2)]
  calc
    Ideal.Quotient.mk (Ideal.span {q}) p = Ideal.Quotient.mk (Ideal.span {q}) r := hpr
    _ = Ideal.Quotient.mk (Ideal.span {q})
          (∑ k ∈ Finset.range (h + 1), Polynomial.C (r.coeff k) * Polynomial.X ^ k) := by
        nth_rw 1 [hr_sum]
    _ = ∑ k ∈ Finset.range (h + 1), (r.coeff k : CPnCohomology h) * muClass h ^ k := by
        simp only [map_sum, map_mul, map_pow, q, mk_C_eq_intCast, muClass]
    _ = ∑ k : Fin (h + 1), (r.coeff k.1 : CPnCohomology h) * muClass h ^ k.1 :=
        (Fin.sum_univ_eq_sum_range (fun k => (r.coeff k : CPnCohomology h) * muClass h ^ k) (h + 1)).symm
    _ = ∑ k : Fin (h + 1),
          (coeffCP h (Ideal.Quotient.mk (Ideal.span {q}) p) k.1 : CPnCohomology h) * muClass h ^ k.1 := by
        refine Finset.sum_congr rfl fun k _ => by rw [hcoeff_eq k]

private lemma coeffCP_int_mul_mu_pow (h : ℕ) (c : ℤ) (j k : ℕ) (hj : j ≤ h) :
    coeffCP h ((c : CPnCohomology h) * muClass h ^ j) k = if k = j then c else 0 := by
  have hmk :
      (c : CPnCohomology h) * muClass h ^ j =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)})
          (Polynomial.C c * Polynomial.X ^ j) := by
    simp only [muClass, map_mul, map_pow, mk_C_eq_intCast]
  rw [hmk, coeffCP_mk]
  by_cases hk : k ≤ h
  · rw [if_pos hk, Polynomial.coeff_C_mul_X_pow]
  · rw [if_neg hk]
    have hkj : k ≠ j := fun h0 => hk (h0 ▸ hj)
    rw [if_neg hkj]

private lemma coeffCP_sum_eq (h : ℕ) (a : Fin (h + 1) → ℤ) (k : Fin (h + 1)) :
    coeffCP h (∑ j : Fin (h + 1), (a j : CPnCohomology h) * muClass h ^ j.1) k.1 = a k := by
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · rw [coeffCP_int_mul_mu_pow h (a k) k.1 k.1 (Nat.le_of_lt_succ k.2), if_pos rfl]
  · intro j _ hj
    rw [coeffCP_int_mul_mu_pow h (a j) j.1 k.1 (Nat.le_of_lt_succ j.2),
      if_neg (Fin.val_ne_of_ne hj.symm)]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private lemma coeffCP_mul (h : ℕ) (u v : CPnCohomology h) (k : ℕ) (hk : k ≤ h) :
    coeffCP h (u * v) k =
      ∑ i ∈ Finset.range (k + 1), coeffCP h u i * coeffCP h v (k - i) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, coeffCP_mk, if_pos hk, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) k]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeffCP_mk, if_pos (hi'.trans hk), coeffCP_mk, if_pos (by omega)]

private def prodDeg (h : ℕ) (m : ℕ) : AddSubgroup (DualNumber (CPnCohomology h)) where
  carrier :=
    {u | (∀ k ≤ h, 2 * k ≠ m → coeffCP h u.fst k = 0) ∧
         (∀ k ≤ h, 2 * k + 2 ≠ m → coeffCP h u.snd k = 0)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    refine ⟨fun k hk hm => ?_, fun k hk hm => ?_⟩
    · simp [hu.1 k hk hm, hv.1 k hk hm]
    · simp [hu.2 k hk hm, hv.2 k hk hm]
  neg_mem' {u} hu := by
    refine ⟨fun k hk hm => ?_, fun k hk hm => ?_⟩
    · simp [hu.1 k hk hm]
    · simp [hu.2 k hk hm]

private noncomputable def prodInlElem (h : ℕ) (k : Fin (h + 1)) (c : ℤ) :
    prodDeg h (2 * k.1) :=
  ⟨TrivSqZeroExt.inl ((c : CPnCohomology h) * muClass h ^ k.1), by
    refine ⟨fun j _ hne => ?_, fun j _ _ => by simp⟩
    simp only [TrivSqZeroExt.fst_inl]
    rw [coeffCP_int_mul_mu_pow h c k.1 j (Nat.le_of_lt_succ k.2),
      if_neg (fun hjk => hne (by rw [hjk]))]⟩

private noncomputable def prodInrElem (h : ℕ) (k : Fin (h + 1)) (c : ℤ) :
    prodDeg h (2 * k.1 + 2) :=
  ⟨TrivSqZeroExt.inr ((c : CPnCohomology h) * muClass h ^ k.1), by
    refine ⟨fun j _ _ => by simp, fun j _ hne => ?_⟩
    simp only [TrivSqZeroExt.snd_inr]
    rw [coeffCP_int_mul_mu_pow h c k.1 j (Nat.le_of_lt_succ k.2),
      if_neg (fun hjk => hne (by rw [hjk]))]⟩

private lemma prodInlElem_zero (h : ℕ) (k : Fin (h + 1)) : prodInlElem h k 0 = 0 := by
  ext <;> simp [prodInlElem]

private lemma prodInrElem_zero (h : ℕ) (k : Fin (h + 1)) : prodInrElem h k 0 = 0 := by
  ext <;> simp [prodInrElem]

private lemma prodInlElem_add (h : ℕ) (k : Fin (h + 1)) (a b : ℤ) :
    prodInlElem h k (a + b) = prodInlElem h k a + prodInlElem h k b := by
  ext <;> simp [prodInlElem, add_mul]

private lemma prodInrElem_add (h : ℕ) (k : Fin (h + 1)) (a b : ℤ) :
    prodInrElem h k (a + b) = prodInrElem h k a + prodInrElem h k b := by
  ext <;> simp [prodInrElem, add_mul]

private lemma tsze_fst_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → DualNumber R) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma tsze_snd_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → DualNumber R) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private noncomputable def prodDecompose (h : ℕ) :
    DualNumber (CPnCohomology h) →+ ⨁ m : ℕ, prodDeg h m where
  toFun u :=
    ∑ k : Fin (h + 1),
      (DirectSum.of (fun m => prodDeg h m) (2 * k.1) (prodInlElem h k (coeffCP h u.fst k.1)) +
        DirectSum.of (fun m => prodDeg h m) (2 * k.1 + 2)
          (prodInrElem h k (coeffCP h u.snd k.1)))
  map_zero' := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [prodInlElem_zero, prodInrElem_zero]
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add, Pi.add_apply,
      prodInlElem_add, prodInrElem_add]
    abel

private lemma sum_prodInlElem_eq (h m : ℕ) (u : CPnCohomology h)
    (hu : ∀ k ≤ h, 2 * k ≠ m → coeffCP h u k = 0) :
    (∑ k : Fin (h + 1),
        DirectSum.of (fun d => prodDeg h d) (2 * k.1) (prodInlElem h k (coeffCP h u k.1))) =
      DirectSum.of (fun d => prodDeg h d) m
        ⟨TrivSqZeroExt.inl u, ⟨fun k hk hm => hu k hk hm, fun _ _ _ => by simp⟩⟩ := by
  by_cases h0 : ∃ k₀ : Fin (h + 1), 2 * k₀.1 = m
  · obtain ⟨k₀, rfl⟩ := h0
    rw [Finset.sum_eq_single k₀]
    · congr 1
      ext
      · simp only [prodInlElem, TrivSqZeroExt.fst_inl]
        have hu_sum := cp_eq_sum_coeffCP h u
        nth_rw 2 [hu_sum]
        rw [Finset.sum_eq_single k₀]
        · intro j _ hj
          have hne : 2 * j.1 ≠ 2 * k₀.1 := fun h1 => hj (Fin.ext (by omega))
          rw [hu j.1 (Nat.le_of_lt_succ j.2) hne, Int.cast_zero, zero_mul]
        · intro hk
          exact (hk (Finset.mem_univ k₀)).elim
      · simp [prodInlElem]
    · intro k _ hk
      have hne : 2 * k.1 ≠ 2 * k₀.1 := fun h1 => hk (Fin.ext (by omega))
      rw [hu k.1 (Nat.le_of_lt_succ k.2) hne, prodInlElem_zero, map_zero]
    · intro hk
      exact (hk (Finset.mem_univ k₀)).elim
  · have hu0 : u = 0 := by
      rw [cp_eq_sum_coeffCP h u]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : 2 * k.1 ≠ m := fun h1 => h0 ⟨k, h1⟩
      rw [hu k.1 (Nat.le_of_lt_succ k.2) hne, Int.cast_zero, zero_mul]
    have hlhs :
        (∑ k : Fin (h + 1),
          DirectSum.of (fun d => prodDeg h d) (2 * k.1) (prodInlElem h k (coeffCP h u k.1))) =
          (0 : ⨁ d : ℕ, prodDeg h d) := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hu0, map_zero, Pi.zero_apply, prodInlElem_zero, map_zero]
    have hrhs :
        (⟨TrivSqZeroExt.inl u, ⟨fun k hk hm => hu k hk hm, fun _ _ _ => by simp⟩⟩ :
            prodDeg h m) = 0 := by
      ext <;> simp [hu0]
    rw [hlhs, hrhs, map_zero]

private lemma sum_prodInrElem_eq (h m : ℕ) (u : CPnCohomology h)
    (hu : ∀ k ≤ h, 2 * k + 2 ≠ m → coeffCP h u k = 0) :
    (∑ k : Fin (h + 1),
        DirectSum.of (fun d => prodDeg h d) (2 * k.1 + 2) (prodInrElem h k (coeffCP h u k.1))) =
      DirectSum.of (fun d => prodDeg h d) m
        ⟨TrivSqZeroExt.inr u, ⟨fun _ _ _ => by simp, fun k hk hm => hu k hk hm⟩⟩ := by
  by_cases h2 : ∃ k₀ : Fin (h + 1), 2 * k₀.1 + 2 = m
  · obtain ⟨k₀, rfl⟩ := h2
    rw [Finset.sum_eq_single k₀]
    · congr 1
      ext
      · simp [prodInrElem]
      · simp only [prodInrElem, TrivSqZeroExt.snd_inr]
        have hu_sum := cp_eq_sum_coeffCP h u
        nth_rw 2 [hu_sum]
        rw [Finset.sum_eq_single k₀]
        · intro j _ hj
          have hne : 2 * j.1 + 2 ≠ 2 * k₀.1 + 2 := fun h1 => hj (Fin.ext (by omega))
          rw [hu j.1 (Nat.le_of_lt_succ j.2) hne, Int.cast_zero, zero_mul]
        · intro hk
          exact (hk (Finset.mem_univ k₀)).elim
    · intro k _ hk
      have hne : 2 * k.1 + 2 ≠ 2 * k₀.1 + 2 := fun h1 => hk (Fin.ext (by omega))
      rw [hu k.1 (Nat.le_of_lt_succ k.2) hne, prodInrElem_zero]
      exact AddMonoidHom.map_zero (DirectSum.of (fun d => prodDeg h d) (2 * k.1 + 2))
    · intro hk
      exact (hk (Finset.mem_univ k₀)).elim
  · have hu0 : u = 0 := by
      rw [cp_eq_sum_coeffCP h u]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : 2 * k.1 + 2 ≠ m := fun h1 => h2 ⟨k, h1⟩
      rw [hu k.1 (Nat.le_of_lt_succ k.2) hne, Int.cast_zero, zero_mul]
    have hlhs :
        (∑ k : Fin (h + 1),
          DirectSum.of (fun d => prodDeg h d) (2 * k.1 + 2) (prodInrElem h k (coeffCP h u k.1))) =
          (0 : ⨁ d : ℕ, prodDeg h d) := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hu0, map_zero, Pi.zero_apply, prodInrElem_zero, map_zero]
    have hrhs :
        (⟨TrivSqZeroExt.inr u, ⟨fun _ _ _ => by simp, fun k hk hm => hu k hk hm⟩⟩ :
            prodDeg h m) = 0 := by
      ext <;> simp [hu0]
    rw [hlhs, hrhs, map_zero]

private lemma prodGradedRing_nonempty (h : ℕ) : Nonempty (GradedRing (prodDeg h)) :=
  ⟨{ one_mem := by
       refine ⟨fun k hk hne => ?_, fun k hk _ => by simp⟩
       simp only [TrivSqZeroExt.fst_one]
       have h1 : (1 : CPnCohomology h) = (1 : ℤ) * muClass h ^ 0 := by simp
       rw [h1, coeffCP_int_mul_mu_pow h 1 0 k (Nat.zero_le h),
         if_neg (fun hk0 => hne (by simp [hk0]))]
     mul_mem := fun {i j u v} hu hv => by
       refine ⟨fun k hk hm => ?_, fun k hk hm => ?_⟩
       · simp only [TrivSqZeroExt.fst_mul]
         rw [coeffCP_mul h u.fst v.fst k hk]
         refine Finset.sum_eq_zero fun a ha => ?_
         have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
         by_cases ha_eq : 2 * a = i
         · have hb_ne : 2 * (k - a) ≠ j := fun hbj => hm (by omega)
           rw [hv.1 (k - a) (by omega) hb_ne, mul_zero]
         · rw [hu.1 a (hak.trans hk) ha_eq, zero_mul]
       · simp only [DualNumber.snd_mul]
         rw [map_add, Pi.add_apply, coeffCP_mul h u.fst v.snd k hk, coeffCP_mul h u.snd v.fst k hk]
         have hs1 : (∑ a ∈ Finset.range (k + 1), coeffCP h u.fst a * coeffCP h v.snd (k - a)) = 0 := by
           refine Finset.sum_eq_zero fun a ha => ?_
           have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
           by_cases ha_eq : 2 * a = i
           · have hb_ne : 2 * (k - a) + 2 ≠ j := fun hbj => hm (by omega)
             rw [hv.2 (k - a) (by omega) hb_ne, mul_zero]
           · rw [hu.1 a (hak.trans hk) ha_eq, zero_mul]
         have hs2 : (∑ a ∈ Finset.range (k + 1), coeffCP h u.snd a * coeffCP h v.fst (k - a)) = 0 := by
           refine Finset.sum_eq_zero fun a ha => ?_
           have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
           by_cases ha_eq : 2 * a + 2 = i
           · have hb_ne : 2 * (k - a) ≠ j := fun hbj => hm (by omega)
             rw [hv.1 (k - a) (by omega) hb_ne, mul_zero]
           · rw [hu.2 a (hak.trans hk) ha_eq, zero_mul]
         rw [hs1, hs2, add_zero]
     decompose' := prodDecompose h
     left_inv := fun u => by
       change DirectSum.coeAddMonoidHom (prodDeg h) (prodDecompose h u) = u
       dsimp only [prodDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
       rw [map_sum]
       simp only [map_add, DirectSum.coeAddMonoidHom_of, Finset.sum_add_distrib]
       ext
       · rw [TrivSqZeroExt.fst_add, tsze_fst_sum, tsze_fst_sum]
         simp only [prodInlElem, prodInrElem, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
           Finset.sum_const_zero, add_zero]
         exact (cp_eq_sum_coeffCP h u.fst).symm
       · rw [TrivSqZeroExt.snd_add, tsze_snd_sum, tsze_snd_sum]
         simp only [prodInlElem, prodInrElem, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
           Finset.sum_const_zero, zero_add]
         exact (cp_eq_sum_coeffCP h u.snd).symm
     right_inv := fun d => by
       induction d using DirectSum.induction_on with
       | zero => simp
       | of m y =>
         rcases y with ⟨y, hy⟩
         change prodDecompose h ((DirectSum.coeAddMonoidHom (prodDeg h))
           (DirectSum.of (fun d => prodDeg h d) m ⟨y, hy⟩)) =
           DirectSum.of (fun d => prodDeg h d) m ⟨y, hy⟩
         rw [DirectSum.coeAddMonoidHom_of]
         dsimp only [prodDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
         rw [Finset.sum_add_distrib, sum_prodInlElem_eq h m y.fst hy.1,
           sum_prodInrElem_eq h m y.snd hy.2, ← map_add]
         congr 1
         ext <;> simp
       | add d₁ d₂ ih₁ ih₂ =>
         change prodDecompose h (DirectSum.coeAddMonoidHom (prodDeg h) (d₁ + d₂)) = d₁ + d₂
         rw [map_add, map_add, ih₁, ih₂] }⟩

private noncomputable def prodPiStar (h : ℕ) : DualNumber ℤ →+* DualNumber (CPnCohomology h) where
  toFun x := TrivSqZeroExt.inl (x.fst : CPnCohomology h) + TrivSqZeroExt.inr (x.snd : CPnCohomology h)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp]
private lemma prodPiStar_fst (h : ℕ) (x : DualNumber ℤ) :
    (prodPiStar h x).fst = (x.fst : CPnCohomology h) := by
  simp [prodPiStar]

@[simp]
private lemma prodPiStar_snd (h : ℕ) (x : DualNumber ℤ) :
    (prodPiStar h x).snd = (x.snd : CPnCohomology h) := by
  simp [prodPiStar]

private lemma part2_counterexample (h s : ℕ) (hs1 : 1 ≤ s) (hsh : s ≤ h) :
    ∃ (H_B : Type) (_ : CommRing H_B) (B_deg : ℕ → AddSubgroup H_B) (_ : GradedRing B_deg)
      (H_E : Type) (_ : CommRing H_E) (E_deg : ℕ → AddSubgroup H_E) (_ : GradedRing E_deg)
      (π_star : H_B →+* H_E) (χ : H_E) (i_star : H_E →+* CPnCohomology h) (ϑ : H_E),
      IsLerayHirsch h H_B B_deg H_E E_deg π_star χ i_star ∧
      ϑ ∈ E_deg (2 * s) ∧ i_star ϑ = muClass h ^ s ∧ ϑ ≠ χ ^ s := by
  obtain ⟨_⟩ := dualGradedRing_nonempty
  obtain ⟨_⟩ := prodGradedRing_nonempty h
  let χ : DualNumber (CPnCohomology h) := TrivSqZeroExt.inl (muClass h)
  let i_star : DualNumber (CPnCohomology h) →+* CPnCohomology h :=
    (TrivSqZeroExt.fstHom ℤ (CPnCohomology h) (CPnCohomology h)).toRingHom
  let ϑ : DualNumber (CPnCohomology h) := (muClass h ^ s, muClass h ^ (s - 1))
  have hχ_pow : ∀ k : ℕ, χ ^ k = TrivSqZeroExt.inl (muClass h ^ k) := fun k => by
    induction k with
    | zero => simp [χ]
    | succ k ih =>
      rw [pow_succ, ih]
      ext <;> simp [χ, pow_succ]
  have hLH_full :
      IsLerayHirsch h (DualNumber ℤ) dualDeg (DualNumber (CPnCohomology h)) (prodDeg h)
        (prodPiStar h) χ i_star := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro α hα
      rw [mem_dualDeg_zero] at hα
      refine ⟨α.fst, ?_⟩
      ext <;> simp [hα]
    · intro d α hα
      refine ⟨fun k hk hm => ?_, fun k hk hm => ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0
          have hd0 : d ≠ 0 := fun h0 => hm (by simp [h0])
          by_cases hd2 : d = 2
          · subst hd2
            rw [mem_dualDeg_two] at hα
            simp [hα]
          · rw [mem_dualDeg_ne hd0 hd2] at hα
            simp [hα]
        · have h1 : (α.fst : CPnCohomology h) = (α.fst : CPnCohomology h) * muClass h ^ 0 := by
            simp
          rw [prodPiStar_fst, h1, coeffCP_int_mul_mu_pow h α.fst 0 k (Nat.zero_le h), if_neg hk0]
      · by_cases hk0 : k = 0
        · subst hk0
          have hd2 : d ≠ 2 := fun h2 => hm (by simp [h2])
          by_cases hd0 : d = 0
          · subst hd0
            rw [mem_dualDeg_zero] at hα
            simp [hα]
          · rw [mem_dualDeg_ne hd0 hd2] at hα
            simp [hα]
        · have h1 : (α.snd : CPnCohomology h) = (α.snd : CPnCohomology h) * muClass h ^ 0 := by
            simp
          rw [prodPiStar_snd, h1, coeffCP_int_mul_mu_pow h α.snd 0 k (Nat.zero_le h), if_neg hk0]
    · refine ⟨fun k hk hm => ?_, fun k hk _ => by simp [χ]⟩
      simp only [χ, TrivSqZeroExt.fst_inl]
      have h1 : muClass h = (1 : ℤ) * muClass h ^ 1 := by simp
      rw [h1, coeffCP_int_mul_mu_pow h 1 1 k (by omega), if_neg (fun hk1 => hm (by simp [hk1]))]
    · intro u
      let α : Fin (h + 1) → DualNumber ℤ := fun k =>
        TrivSqZeroExt.inl (coeffCP h u.fst k.1) + TrivSqZeroExt.inr (coeffCP h u.snd k.1)
      refine ⟨α, ?_, fun β hβ => ?_⟩
      · ext
        · rw [tsze_fst_sum]
          simp only [hχ_pow, TrivSqZeroExt.fst_mul, prodPiStar_fst, TrivSqZeroExt.fst_inl,
            α, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero]
          exact cp_eq_sum_coeffCP h u.fst
        · rw [tsze_snd_sum]
          simp only [hχ_pow, DualNumber.snd_mul, prodPiStar_fst, prodPiStar_snd,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, zero_add,
            α, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_inr, add_zero]
          exact cp_eq_sum_coeffCP h u.snd
      · funext k
        have hfst :
            u.fst = ∑ j : Fin (h + 1), ((β j).fst : CPnCohomology h) * muClass h ^ j.1 := by
          have := congrArg TrivSqZeroExt.fst hβ
          rw [tsze_fst_sum] at this
          simpa only [hχ_pow, TrivSqZeroExt.fst_mul, prodPiStar_fst, TrivSqZeroExt.fst_inl] using this
        have hsnd :
            u.snd = ∑ j : Fin (h + 1), ((β j).snd : CPnCohomology h) * muClass h ^ j.1 := by
          have := congrArg TrivSqZeroExt.snd hβ
          rw [tsze_snd_sum] at this
          simpa only [hχ_pow, DualNumber.snd_mul, prodPiStar_fst, prodPiStar_snd,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, zero_add] using this
        ext
        · simp only [α, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
          exact (coeffCP_sum_eq h (fun j => (β j).fst) k).symm.trans
            (congrArg (fun x => coeffCP h x k.1) hfst.symm)
        · simp only [α, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
          exact (coeffCP_sum_eq h (fun j => (β j).snd) k).symm.trans
            (congrArg (fun x => coeffCP h x k.1) hsnd.symm)
    · rfl
    · intro d α hd hα
      change (prodPiStar h α).fst = 0
      by_cases hd2 : d = 2
      · subst hd2
        rw [mem_dualDeg_two] at hα
        simp [hα]
      · rw [mem_dualDeg_ne (Nat.ne_of_gt hd) hd2] at hα
        simp [hα]
  refine ⟨DualNumber ℤ, inferInstance, dualDeg, inferInstance, DualNumber (CPnCohomology h),
    inferInstance, prodDeg h, inferInstance, prodPiStar h, χ, i_star, ϑ, hLH_full, ?_, rfl, ?_⟩
  · refine ⟨fun k hk hm => ?_, fun k hk hm => ?_⟩
    · simp only [ϑ, TrivSqZeroExt.fst_mk]
      have h1 : muClass h ^ s = (1 : ℤ) * muClass h ^ s := by simp
      rw [h1, coeffCP_int_mul_mu_pow h 1 s k hsh, if_neg (fun hks => hm (by simp [hks]))]
    · simp only [ϑ, TrivSqZeroExt.snd_mk]
      have h1 : muClass h ^ (s - 1) = (1 : ℤ) * muClass h ^ (s - 1) := by simp
      rw [h1, coeffCP_int_mul_mu_pow h 1 (s - 1) k (by omega), if_neg (fun hks => hm (by omega))]
  · intro heq
    have hsnd := congrArg (fun u => coeffCP h (TrivSqZeroExt.snd u) (s - 1)) heq
    have hL : coeffCP h (TrivSqZeroExt.snd ϑ) (s - 1) = 1 := by
      simp only [ϑ, TrivSqZeroExt.snd_mk]
      have h1 : muClass h ^ (s - 1) = (1 : ℤ) * muClass h ^ (s - 1) := by simp
      rw [h1, coeffCP_int_mul_mu_pow h 1 (s - 1) (s - 1) (by omega), if_pos rfl]
    have hR : coeffCP h (TrivSqZeroExt.snd (χ ^ s)) (s - 1) = 0 := by
      rw [hχ_pow s, TrivSqZeroExt.snd_inl, map_zero, Pi.zero_apply]
    omega

end Counterexample

end OMA.P_mo_302020

theorem OMA.solution : type_of% @OMA.S_mo_302020.main := by
  refine ⟨?_, ?_⟩
  · intro H_B H_E _ _ B_deg _ E_deg _ h s π_star χ i_star hs1 hsh hLH
    exact OMA.P_mo_302020.part1_characterization B_deg E_deg h s π_star χ i_star hs1 hsh hLH
  · intro h s hs1 hsh
    exact OMA.P_mo_302020.part2_counterexample h s hs1 hsh
