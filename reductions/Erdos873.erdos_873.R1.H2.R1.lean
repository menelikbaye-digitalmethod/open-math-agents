import OMAReductions.R_Erdos873_erdos_873_R1
import Mathlib

/-!
# Isolating large shifted gcds in the dyadic LCM-window bound

Credit: @pRizz

Use the first 2d+2 terms of each window. If every pairwise gcd raised to
(2d+2)^2 is at most i+1, the product estimate forces the LCM to be at
least (i+1)^(2d+1). The contribution of those windows has a bound without
any further hypothesis. The two remaining cases distinguish large gcds
of adjacent terms from those occurring only at longer offsets.
-/

namespace OMA.R_Erdos873_erdos_873_R1_H2_R1

open Finset Filter

private lemma gcd_prod_dvd {s : Finset ℕ} (f : ℕ → ℕ) (x : ℕ) :
    x.gcd (∏ j ∈ s, f j) ∣ ∏ j ∈ s, x.gcd (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (gcd_mul_dvd_mul_gcd x (f j) (∏ t ∈ s, f t)).trans (Nat.mul_dvd_mul_left _ ih)

/-- A coarse product estimate for windows whose pairwise gcds are bounded. -/
theorem product_le_lcm_mul_pow (A : ℕ → ℕ) (k G : ℕ) (hG : 1 ≤ G)
    (hpos : ∀ j < k, 0 < A j)
    (hg : ∀ i j, i < j → j < k → (A j).gcd (A i) ≤ G) :
    (∏ j ∈ range k, A j) ≤ (range k).lcm A * G ^ (k*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih (fun j hj => hpos j (by omega)) (fun i j hij hj => hg i j hij (by omega))
    let L := (range k).lcm A
    have hL : L ∣ ∏ j ∈ range k, A j :=
      Finset.lcm_dvd (fun j hj => Finset.dvd_prod_of_mem A hj)
    have hprodpos : 0 < ∏ j ∈ range k, (A k).gcd (A j) :=
      Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (hpos k (by omega))
    have hdiv : (A k).gcd L ∣ ∏ j ∈ range k, (A k).gcd (A j) :=
      (Nat.gcd_dvd_gcd_of_dvd_right _ hL).trans (gcd_prod_dvd A (A k))
    have hbound : (A k).gcd L ≤ G ^ k := by
      calc
        _ ≤ ∏ j ∈ range k, (A k).gcd (A j) := Nat.le_of_dvd hprodpos hdiv
        _ ≤ ∏ _ ∈ range k, G := Finset.prod_le_prod' fun j hj => hg j k (mem_range.mp hj) (by omega)
        _ = _ := by simp
    rw [Finset.prod_range_succ, Finset.range_add_one, Finset.lcm_insert]
    change (∏ j ∈ range k, A j) * A k ≤ (A k).lcm L * G ^ ((k+1)*(k+1))
    calc
      _ ≤ (L * G ^ (k*k)) * A k := Nat.mul_le_mul_right _ ih
      _ = (A k).lcm L * ((A k).gcd L * G ^ (k*k)) := by
        calc
          _ = (A k * L) * G ^ (k*k) := by ac_rfl
          _ = ((A k).gcd L * (A k).lcm L) * G ^ (k*k) := by rw [Nat.gcd_mul_lcm]
          _ = _ := by ac_rfl
      _ ≤ (A k).lcm L * (G ^ k * G ^ (k*k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbound)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by nlinarith))

private lemma index_le_value {a : ℕ → ℕ} (ha0 : 0 < a 0) (ha : StrictMono a) (i : ℕ) :
    i + 1 ≤ a i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have h : a i < a (i+1) := ha (Nat.lt_succ_self i)
    omega

private theorem card_pow_lt_pointwise {Q : Finset ℕ} {e N : ℕ} (hN : 1 < N)
    (h : ∀ i ∈ Q, (i+1)^e < N) : Q.card ^ e < N := by
  by_cases hn : Q.Nonempty
  · let i := Q.max' hn
    have hi : i ∈ Q := Q.max'_mem hn
    have hsub : Q ⊆ range (i+1) := fun j hj =>
      mem_range.mpr (Nat.lt_succ_of_le (Q.le_max' j hj))
    have hs : Q.card ≤ i+1 := by simpa using card_le_card hsub
    exact (Nat.pow_le_pow_left hs e).trans_lt (h i hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact (Nat.pow_le_pow_left (show 0 ≤ (1 : ℕ) by omega) e).trans_lt (by simpa using hN)

private lemma prefix_le {a : ℕ → ℕ} (ha0 : 0 < a 0) (ha : StrictMono a)
    {i k l : ℕ} (h : k ≤ l) :
    (range k).lcm (fun j => a (i+j)) ≤ (range l).lcm (fun j => a (i+j)) :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j _ =>
    ((Nat.zero_lt_succ _).trans_le (index_le_value ha0 ha (i+j))).ne')))
    (Finset.lcm_mono (range_mono h))

private theorem small_gcd_index {a : ℕ → ℕ} (ha0 : 0 < a 0) (ha : StrictMono a)
    {i d k N : ℕ} (hk : 2*d+2 ≤ k)
    (hL : (range k).lcm (fun j => a (i+j)) < N)
    (hg : ∀ j l : Fin (2*d+2), j.val < l.val →
      ((a (i+l.val)).gcd (a (i+j.val))) ^ ((2*d+2)*(2*d+2)) ≤ i+1) :
    (i+1)^(2*d) < N := by
  classical
  let n := 2*d+2
  let A (j : ℕ) := a (i+j)
  let pairs := ((range n) ×ˢ (range n)).filter (fun p : ℕ × ℕ => p.1 < p.2)
  let f (p : ℕ × ℕ) := (A p.2).gcd (A p.1)
  let G := pairs.sup f
  have hpairs : pairs.Nonempty := by
    have hn : 2 ≤ n := by dsimp [n]; omega
    exact ⟨(0,1), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by decide⟩⟩
  obtain ⟨p, hp, hmax⟩ := pairs.exists_mem_eq_sup hpairs f
  obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
  obtain ⟨hj, hl⟩ := mem_product.mp hmem
  have hGpow : G^(n*n) ≤ i+1 := by
    rw [show G = f p from hmax]
    exact hg ⟨p.1, mem_range.mp hj⟩ ⟨p.2, mem_range.mp hl⟩ hlt
  have hG : 1 ≤ G := by
    rw [show G = f p from hmax]
    exact Nat.gcd_pos_of_pos_left _ ((Nat.zero_lt_succ _).trans_le
      (index_le_value ha0 ha (i+p.2)))
  have hpair (j l : ℕ) (hjl : j<l) (hln : l<n) : (A l).gcd (A j) ≤ G := by
    have hmem : (j,l) ∈ pairs :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hln⟩, hjl⟩
    exact Finset.le_sup (f := f) hmem
  have hprod : (i+1)^n ≤ ∏ j ∈ range n, A j := by
    calc
      _ = ∏ _ ∈ range n, (i+1) := by simp
      _ ≤ _ := Finset.prod_le_prod' fun j _ =>
        (by omega : i+1 ≤ i+j+1).trans (index_le_value ha0 ha _)
  have hb := product_le_lcm_mul_pow A n G hG
    (fun j _ => (Nat.zero_lt_succ _).trans_le (index_le_value ha0 ha (i+j))) hpair
  have hcancel : (i+1)^(2*d+1) * (i+1) ≤ ((range n).lcm A) * (i+1) := by
    calc
      _ = (i+1)^n := by rw [← pow_succ]
      _ ≤ ((range n).lcm A) * G^(n*n) := hprod.trans hb
      _ ≤ _ := Nat.mul_le_mul_left _ hGpow
  have hgrowth := Nat.le_of_mul_le_mul_right hcancel (show 0 < i+1 by omega)
  exact (Nat.pow_le_pow_right (by omega : 0 < i+1) (by omega : 2*d ≤ 2*d+1)).trans_lt
    (hgrowth.trans_lt ((prefix_le ha0 ha hk).trans_lt hL))

private lemma sum_three_pow_lt {x y z d N : ℕ} (hN : 3^(2*d) < N)
    (hx : x^(2*d)<N) (hy : y^(2*d)<N) (hz : z^(2*d)<N) :
    (x+y+z)^d < N := by
  let M := max x (max y z)
  have hM : M^(2*d)<N := by
    change (max x (max y z))^(2*d)<N
    by_cases hxy : x ≤ max y z
    · rw [max_eq_right hxy]
      by_cases hyz : y ≤ z
      · rwa [max_eq_right hyz]
      · rwa [max_eq_left (by omega : z ≤ y)]
    · rwa [max_eq_left (by omega : max y z ≤ x)]
  have hsum : x+y+z ≤ 3*M := by
    have hxM : x≤M := le_max_left _ _
    have hyM : y≤M := (le_max_left y z).trans (le_max_right _ _)
    have hzM : z≤M := (le_max_right y z).trans (le_max_right _ _)
    omega
  have hmul : 3^(2*d)*M^(2*d) < N*N :=
    (Nat.mul_le_mul_left _ hM.le).trans_lt (Nat.mul_lt_mul_of_pos_right hN (by omega))
  have hpow : ((3*M)^d)^2 < N^2 := by
    rw [← pow_mul, mul_comm d 2, mul_pow, pow_two N]
    exact hmul
  have hlt : (3*M)^d < N := by
    by_contra! h
    exact (not_le_of_gt hpow) (Nat.pow_le_pow_left h 2)
  exact (Nat.pow_le_pow_left hsum d).trans_lt hlt

private lemma cast_lt_root {C N d : ℕ} (hd : 1 ≤ d) (hC : C^d<N) :
    (C:ℝ) < (N:ℝ)^((1:ℝ)/(d:ℝ)) := by
  let R : ℝ := (N:ℝ)^((1:ℝ)/(d:ℝ))
  have hx : (0:ℝ) ≤ N := by positivity
  have hr : 0 ≤ R := Real.rpow_nonneg hx _
  have hdne : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hrd : R^d=(N:ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_mul_natCast hx, div_mul_cancel₀ (1:ℝ) hdne, Real.rpow_one]
  have hc : (C:ℝ)^d<(N:ℝ) := by exact_mod_cast hC
  change (C:ℝ)<R
  by_contra! h
  have hl : R^d≤(C:ℝ)^d := by gcongr
  rw [hrd] at hl
  exact (not_le_of_gt hc) hl

/-- Good windows having a large gcd between adjacent terms in their first 2d+2 positions. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k : ℕ, 2*d+2 ≤ k ∧ ∀ᶠ m : ℕ in atTop,
      ((range (2^m)).filter (fun i =>
        (range k).lcm (fun j => a (i+j)) < 2^m ∧
        ∃ j : Fin (2*d+1), i+1 <
          ((a (i+j.val+1)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2)))).card^(2*d) < 2^m

/-- Good windows with small adjacent gcds but a large gcd between non-adjacent terms. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k : ℕ, 2*d+2 ≤ k ∧ ∀ᶠ m : ℕ in atTop,
      ((range (2^m)).filter (fun i =>
        (range k).lcm (fun j => a (i+j)) < 2^m ∧
        (¬ ∃ j : Fin (2*d+1), i+1 <
          ((a (i+j.val+1)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2))) ∧
        ∃ j l : Fin (2*d+2), j.val < l.val ∧ i+1 <
          ((a (i+l.val)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2)))).card^(2*d) < 2^m

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R1.H2 := by
  classical
  intro h1 h2 a d ha0 ha hd
  obtain ⟨k1, hk1, hA⟩ := h1 a d ha0 ha hd
  obtain ⟨k2, hk2, hB⟩ := h2 a d ha0 ha hd
  let k := max k1 k2
  have hk : 2*d+2 ≤ k := hk1.trans (le_max_left _ _)
  refine ⟨k, ?_⟩
  filter_upwards [hA, hB, eventually_ge_atTop (3^(2*d))] with m hAm hBm hm
  let N := 2^m
  have hN : 3^(2*d)<N := hm.trans_lt (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)))
  have hN1 : 1<N := by
    have h := Nat.pow_pos (n := 2*d) (by decide : 0<(3:ℕ))
    omega
  let Adj (i : ℕ) := ∃ j : Fin (2*d+1), i+1 <
    ((a (i+j.val+1)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2))
  let Large (i : ℕ) := ∃ j l : Fin (2*d+2), j.val<l.val ∧ i+1 <
    ((a (i+l.val)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2))
  let Q := (range N).filter (fun i => (range k).lcm (fun j => a (i+j)) < N)
  let A := Q.filter Adj
  let B := Q.filter (fun i => ¬ Adj i ∧ Large i)
  let C := Q.filter (fun i => ¬ Adj i ∧ ¬ Large i)
  have haSub : A ⊆ (range N).filter (fun i =>
      (range k1).lcm (fun j => a (i+j)) < N ∧ Adj i) := by
    intro i hi
    obtain ⟨hiq, hadj⟩ := mem_filter.mp hi
    obtain ⟨hir, hil⟩ := mem_filter.mp hiq
    exact mem_filter.mpr ⟨hir, (prefix_le ha0 ha (le_max_left _ _)).trans_lt hil, hadj⟩
  have hbSub : B ⊆ (range N).filter (fun i =>
      (range k2).lcm (fun j => a (i+j)) < N ∧ ¬ Adj i ∧ Large i) := by
    intro i hi
    obtain ⟨hiq, hlarge⟩ := mem_filter.mp hi
    obtain ⟨hir, hil⟩ := mem_filter.mp hiq
    exact mem_filter.mpr ⟨hir, (prefix_le ha0 ha (le_max_right _ _)).trans_lt hil, hlarge⟩
  have hAp : A.card^(2*d)<N := (Nat.pow_le_pow_left (card_le_card haSub) _).trans_lt hAm
  have hBp : B.card^(2*d)<N := (Nat.pow_le_pow_left (card_le_card hbSub) _).trans_lt hBm
  have hCp : C.card^(2*d)<N := card_pow_lt_pointwise hN1 (fun i hi => by
    obtain ⟨hq, _, hlarge⟩ := mem_filter.mp hi
    have hL := (mem_filter.mp hq).2
    exact small_gcd_index ha0 ha hk hL
      (fun j l hjl => not_lt.mp (fun hh => hlarge ⟨j, l, hjl, hh⟩)))
  have hcover : Q ⊆ (A ∪ B) ∪ C := by
    intro i hi
    by_cases h : Adj i
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,h⟩))))
    · by_cases hl : Large i
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,h,hl⟩))))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,h,hl⟩))
  have hcard : Q.card ≤ A.card+B.card+C.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  exact cast_lt_root hd ((Nat.pow_le_pow_left hcard _).trans_lt (sum_three_pow_lt hN hAp hBp hCp))

end OMA.R_Erdos873_erdos_873_R1_H2_R1
