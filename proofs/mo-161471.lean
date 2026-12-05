import OMAStatements.S_mo_161471
import Mathlib

namespace MO161471

open Finset

abbrev V (m : ℕ) := Fin m × Fin 3

def psi {m : ℕ} (s : Finset (V m)) (i : Fin m) : Finset (Fin 3) :=
  univ.filter (fun x => (i, x) ∈ s)

lemma psi_mono {m : ℕ} {s t : Finset (V m)} (h : s ⊆ t) (i : Fin m) : psi s i ⊆ psi t i := by
  intro x hx
  simp only [psi, mem_filter, mem_univ, true_and] at hx ⊢
  exact h hx

def K (m : ℕ) : AbstractSimplicialComplex (V m) where
  faces := {s | s.Nonempty ∧ ∃ i, (psi s i).card ≤ 1}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts htne => ⟨htne, ?_⟩⟩
    obtain ⟨i, hi⟩ := hs.2
    exact ⟨i, le_trans (card_le_card (psi_mono hts i)) hi⟩
  singleton_mem := by
    intro v
    refine ⟨singleton_nonempty v, v.1, ?_⟩
    apply card_le_one.mpr
    intro a ha b hb
    simp only [psi, mem_filter, mem_univ, true_and, mem_singleton] at ha hb
    rw [← ha] at hb
    simpa using (Prod.ext_iff.mp hb).2.symm

lemma mem_faces {m : ℕ} (s : Finset (V m)) :
    s ∈ (K m).faces ↔ s.Nonempty ∧ ∃ i, (psi s i).card ≤ 1 := Iff.rfl

def Phi {m : ℕ} (g : Fin m → Finset (Fin 3)) : Finset (V m) :=
  univ.filter (fun v => v.2 ∈ g v.1)

lemma psi_Phi {m : ℕ} (g : Fin m → Finset (Fin 3)) : psi (Phi g) = g := by
  funext i; ext x; simp [psi, Phi]

lemma Phi_psi {m : ℕ} (s : Finset (V m)) : Phi (psi s) = s := by
  ext v; simp [psi, Phi]

lemma card_Phi {m : ℕ} (g : Fin m → Finset (Fin 3)) :
    (Phi g).card = ∑ i, (g i).card := by
  rw [Phi, card_filter, Fintype.sum_prod_type]
  congr 1
  funext i
  rw [← card_filter]
  congr 1
  ext x
  simp

def T : Finset (Finset (Fin 3)) := univ.filter (fun t => ¬ t.card ≤ 1)

lemma sumT : ∑ t ∈ T, (-1 : ℤ) ^ t.card = 2 := by decide

lemma bad_sum (m : ℕ) :
    ∑ s ∈ univ.filter (fun s : Finset (V m) => ∀ i, psi s i ∈ T), (-1 : ℤ) ^ s.card = 2 ^ m := by
  have h1 : ∑ s ∈ univ.filter (fun s : Finset (V m) => ∀ i, psi s i ∈ T), (-1 : ℤ) ^ s.card =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin m => T), ∏ i, (-1 : ℤ) ^ (g i).card := by
    apply Finset.sum_nbij' psi Phi
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      simpa [Fintype.mem_piFinset] using hs
    · intro g hg
      simp only [mem_filter, mem_univ, true_and, psi_Phi]
      simpa [Fintype.mem_piFinset] using hg
    · intro s _; exact Phi_psi s
    · intro g _; exact psi_Phi g
    · intro s _
      rw [Finset.prod_pow_eq_pow_sum, ← card_Phi, Phi_psi]
  have h2 := Finset.prod_univ_sum (fun _ : Fin m => T) (fun _ t => (-1 : ℤ) ^ t.card)
  beta_reduce at h2
  rw [h1, ← h2]
  simp [sumT]

end MO161471

namespace MO161471

open Finset

lemma euler (m : ℕ) (hm : 0 < m) [DecidablePred (fun s : Finset (V m) => s ∈ (K m).faces)] :
    ∑ s ∈ univ.filter (fun s : Finset (V m) => s ∈ (K m).faces), (-1 : ℤ) ^ (s.card - 1) =
      1 + 2 ^ m := by
  have hneg : ∑ s ∈ univ.filter (fun s : Finset (V m) => s ∈ (K m).faces),
      (-1 : ℤ) ^ (s.card - 1) =
      - ∑ s ∈ univ.filter (fun s : Finset (V m) => s ∈ (K m).faces), (-1 : ℤ) ^ s.card := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    simp only [mem_filter, mem_univ, true_and, mem_faces] at hs
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 :=
      Nat.exists_eq_add_one_of_ne_zero (Finset.card_ne_zero.mpr hs.1)
    rw [hk, Nat.add_sub_cancel, pow_succ]
    ring
  have htot : ∑ s : Finset (V m), (-1 : ℤ) ^ s.card = 0 := by
    have := Finset.sum_powerset_neg_one_pow_card (x := (univ : Finset (V m)))
    rw [Finset.powerset_univ] at this
    rw [this]
    have hne : (univ : Finset (V m)) ≠ ∅ := by
      apply Finset.univ_nonempty_iff.mpr ?_ |>.ne_empty
      exact ⟨(⟨0, hm⟩, 0)⟩
    simp [hne]
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (V m)))
    (fun s => s ∈ (K m).faces) (fun s => (-1 : ℤ) ^ s.card)
  have hnot : univ.filter (fun s : Finset (V m) => ¬ s ∈ (K m).faces) =
      insert ∅ (univ.filter (fun s : Finset (V m) => ∀ i, psi s i ∈ T)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_faces, mem_insert, T]
    constructor
    · intro h
      by_cases he : s = ∅
      · exact Or.inl he
      · right
        intro i
        exact fun hc => h ⟨Finset.nonempty_iff_ne_empty.mpr he, i, hc⟩
    · rintro (h | h)
      · rintro ⟨hn, -⟩
        rw [h] at hn
        exact Finset.not_nonempty_empty hn
      · rintro ⟨-, i, hi⟩
        exact h i hi
  have hemp : (∅ : Finset (V m)) ∉ univ.filter (fun s : Finset (V m) => ∀ i, psi s i ∈ T) := by
    simp only [mem_filter, mem_univ, true_and, not_forall]
    refine ⟨⟨0, hm⟩, ?_⟩
    simp [psi, T]
  rw [hnot, Finset.sum_insert hemp, bad_sum, htot] at hsplit
  rw [hneg]
  simp only [card_empty, pow_zero] at hsplit
  linarith

def F {m : ℕ} (i : Fin m) (x : Fin 3) : Finset (V m) := univ.filter (fun v => v.1 ≠ i ∨ v = (i, x))

lemma psi_F_self {m : ℕ} (i : Fin m) (x : Fin 3) : psi (F i x) i = {x} := by
  ext y; simp [psi, F]

lemma psi_F_other {m : ℕ} (i j : Fin m) (x : Fin 3) (h : j ≠ i) : psi (F i x) j = univ := by
  ext y; simp [psi, F, h]

lemma F_face {m : ℕ} (i : Fin m) (x : Fin 3) : F i x ∈ (K m).faces := by
  refine ⟨⟨(i, x), by simp [F]⟩, i, ?_⟩
  rw [psi_F_self]; simp

lemma F_facet {m : ℕ} (i : Fin m) (x : Fin 3) : OMA.S_mo_161471.IsFacet (K m) (F i x) := by
  refine ⟨F_face i x, fun t ht hFt => ?_⟩
  obtain ⟨-, j, hj⟩ := (mem_faces t).mp ht
  have hji : j = i := by
    by_contra hne
    have := card_le_card (psi_mono hFt j)
    rw [psi_F_other i j x hne] at this
    simp at this
    omega
  subst hji
  apply le_antisymm _ hFt
  intro v hv
  simp only [F, mem_filter, mem_univ, true_and]
  by_cases h1 : v.1 = j
  · right
    have hx : x ∈ psi t j := psi_mono hFt j (by rw [psi_F_self]; simp)
    have hv2 : v.2 ∈ psi t j := by simp [psi, ← h1, hv]
    have := Finset.card_le_one.mp hj _ hv2 _ hx
    exact Prod.ext h1 this
  · left; exact h1

lemma facet_eq {m : ℕ} (s : Finset (V m)) (hs : OMA.S_mo_161471.IsFacet (K m) s) :
    ∃ p : V m, s = F p.1 p.2 := by
  obtain ⟨hface, hmax⟩ := hs
  obtain ⟨-, i, hi⟩ := (mem_faces s).mp hface
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hi
  refine ⟨(i, x), (hmax _ (F_face i x) ?_).symm⟩
  intro v hv
  simp only [F, mem_filter, mem_univ, true_and]
  by_cases h1 : v.1 = i
  · right
    have hv2 : v.2 ∈ psi s i := by simp [psi, ← h1, hv]
    have := hx hv2
    rw [mem_singleton] at this
    exact Prod.ext h1 this
  · left; exact h1

lemma facets_le (m : ℕ) [DecidablePred (fun s : Finset (V m) => OMA.S_mo_161471.IsFacet (K m) s)] :
    (univ.filter (fun s : Finset (V m) => OMA.S_mo_161471.IsFacet (K m) s)).card ≤ m * 3 := by
  calc (univ.filter (fun s : Finset (V m) => OMA.S_mo_161471.IsFacet (K m) s)).card
      ≤ (univ.image (fun p : V m => F p.1 p.2)).card := by
        apply card_le_card
        intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        obtain ⟨p, hp⟩ := facet_eq s hs
        simp only [mem_image, mem_univ, true_and]
        exact ⟨p, hp.symm⟩
    _ ≤ (univ : Finset (V m)).card := card_image_le
    _ = m * 3 := by simp

lemma facets_ge (m : ℕ) (hm : 0 < m)
    [DecidablePred (fun s : Finset (V m) => OMA.S_mo_161471.IsFacet (K m) s)] :
    2 ≤ (univ.filter (fun s : Finset (V m) => OMA.S_mo_161471.IsFacet (K m) s)).card := by
  have hne : F (⟨0, hm⟩ : Fin m) 0 ≠ F ⟨0, hm⟩ 1 := by
    intro h
    have : ((⟨0, hm⟩ : Fin m), (1 : Fin 3)) ∈ F (⟨0, hm⟩ : Fin m) 0 := by
      rw [h]; simp [F]
    simp [F] at this
  calc 2 = ({F (⟨0, hm⟩ : Fin m) 0, F ⟨0, hm⟩ 1} : Finset (Finset (V m))).card :=
        (card_pair hne).symm
    _ ≤ _ := by
        apply card_le_card
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        simp only [mem_filter, mem_univ, true_and]
        rcases hs with rfl | rfl
        · exact F_facet _ _
        · exact F_facet _ _

end MO161471

namespace MO161471

lemma anal (C : ℝ) (hC : 1 ≤ C) (m : ℕ) (hm : 3072 * C ^ 2 < m) (f : ℕ) (hf2 : 2 ≤ f)
    (hf : f ≤ m * 3) : ((m * 3 : ℕ) : ℝ) ^ (C * Real.log f) < 1 + 2 ^ m := by
  have hmpos : (0 : ℝ) < m := by nlinarith
  set N : ℝ := ((m * 3 : ℕ) : ℝ) with hN
  have hN' : N = 3 * m := by rw [hN]; push_cast; ring
  have hN1 : 1 ≤ N := by
    rw [hN']
    have : (1 : ℝ) ≤ m := by
      have : 0 < m := by exact_mod_cast hmpos
      exact_mod_cast this
    linarith
  have hfpos : (0 : ℝ) < f := by
    have : (2 : ℝ) ≤ f := by exact_mod_cast hf2
    linarith
  have hfN : (f : ℝ) ≤ N := by rw [hN]; exact_mod_cast hf
  have hlogf : Real.log f ≤ Real.log N := Real.log_le_log hfpos hfN
  set L := Real.log N with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hN1
  have h1 : N ^ (C * Real.log f) ≤ N ^ (C * L) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have h2 : N ^ (C * L) = Real.exp (C * L ^ 2) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1
    rw [← hL]; ring
  -- L ^ 4 ≤ 256 N
  have h3 : L ≤ N ^ ((4 : ℕ) : ℝ)⁻¹ / ((4 : ℕ) : ℝ)⁻¹ :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h4 : L ^ 4 ≤ 256 * N := by
    have h5 : (N ^ ((4 : ℕ) : ℝ)⁻¹) ^ (4 : ℕ) = N := Real.rpow_inv_natCast_pow (by linarith)
      (by norm_num)
    have h6 : L ≤ 4 * N ^ ((4 : ℕ) : ℝ)⁻¹ := by
      have : N ^ ((4 : ℕ) : ℝ)⁻¹ / ((4 : ℕ) : ℝ)⁻¹ = 4 * N ^ ((4 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp
      linarith
    calc L ^ 4 ≤ (4 * N ^ ((4 : ℕ) : ℝ)⁻¹) ^ 4 := pow_le_pow_left₀ hL0 h6 4
      _ = 256 * (N ^ ((4 : ℕ) : ℝ)⁻¹) ^ (4 : ℕ) := by ring
      _ = 256 * N := by rw [h5]
  have h7 : C * L ^ 2 < m / 2 := by
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    have hm2 : (0 : ℝ) ≤ m / 2 := by linarith
    have h8 : (m / 2 : ℝ) ^ 2 ≤ (C * L ^ 2) ^ 2 := pow_le_pow_left₀ hm2 hcon 2
    have h9 : (C * L ^ 2) ^ 2 = C ^ 2 * L ^ 4 := by ring
    rw [h9] at h8
    have h10 : C ^ 2 * L ^ 4 ≤ C ^ 2 * (256 * N) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [hN'] at h10
    nlinarith
  have h11 : (m / 2 : ℝ) < m * Real.log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  have h12 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  calc N ^ (C * Real.log f) ≤ N ^ (C * L) := h1
    _ = Real.exp (C * L ^ 2) := h2
    _ < Real.exp (m * Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    _ = 2 ^ m := h12.symm
    _ < 1 + 2 ^ m := by linarith

end MO161471

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161471.main) := by
  rintro ⟨C, hC, h⟩
  set m : ℕ := ⌈3072 * C ^ 2⌉₊ + 1 with hmdef
  have hm : 3072 * C ^ 2 < m := by
    rw [hmdef]; push_cast
    have := Nat.le_ceil (3072 * C ^ 2)
    linarith
  have hm0 : 0 < m := by omega
  classical
  have hf2 : 2 ≤ OMA.S_mo_161471.numFacets (MO161471.K m) := by
    unfold OMA.S_mo_161471.numFacets
    exact MO161471.facets_ge m hm0
  have hf : OMA.S_mo_161471.numFacets (MO161471.K m) ≤ m * 3 := by
    unfold OMA.S_mo_161471.numFacets
    exact MO161471.facets_le m
  have hχ : OMA.S_mo_161471.eulerChar (MO161471.K m) = 1 + 2 ^ m := by
    unfold OMA.S_mo_161471.eulerChar
    exact MO161471.euler m hm0
  have := h (m * 3) _ (MO161471.V m) (MO161471.K m) (by simp) hf2 rfl
  rw [hχ] at this
  have hlt := MO161471.anal C hC m hm _ hf2 hf
  have habs : |(((1 + 2 ^ m : ℤ)) : ℝ)| = 1 + 2 ^ m := by
    push_cast
    exact abs_of_pos (by positivity)
  rw [habs] at this
  linarith
