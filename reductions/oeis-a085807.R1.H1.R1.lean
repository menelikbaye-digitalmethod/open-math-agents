import OMAReductions.R_oeis_a085807_R1
import Mathlib

-- Credit: @i-kacba

/-! # Exchange of two bands in a symmetric Toeplitz permanent

The expansion into row subsets adapts wispiANt's argument in the sibling reduction
`oeis-a085807.R1.H2.R1`. For positive distance e the coefficient from marking
every row is 1 exactly when 2e divides the order. Marked edges reverse color in
alternating blocks of e vertices. Counting the smaller color class bounds the
degree and allows the residual hypotheses to sum only the possible lower terms. -/

namespace OMA.R_oeis_a085807_R1_H1_R1

open Finset OMA.S_oeis_a085807

private theorem forced_forward {n e : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, (σ i).val = i.val + e ∨ i.val = (σ i).val + e)
    {r : ℕ} (hr : r < e) (k : ℕ) (hx : r + k * (e+e) < n) :
    (σ ⟨r + k * (e+e), hx⟩).val = r + k * (e+e) + e := by
  induction k with
  | zero =>
    let i : Fin n := ⟨r+0*(e+e),hx⟩
    change (σ i).val = i.val + e
    have hi : i.val = r := by simp [i]
    rcases hσ i with h | h <;> omega
  | succ k ih =>
    simp only [Nat.succ_mul] at hx ⊢
    let i : Fin n := ⟨r + k*(e+e), by omega⟩
    let j : Fin n := ⟨r + (k*(e+e) + (e+e)), hx⟩
    have hi : (σ i).val = i.val + e := ih i.isLt
    rcases hσ j with h | h
    · exact h
    · have heq : σ i = σ j := by
        apply Fin.ext
        dsimp [i,j] at hi h ⊢; omega
      have := congrArg Fin.val (σ.injective heq)
      dsimp [i,j] at this; omega

/-- A permutation supported at one distance forces every residue chain to have even length. -/
theorem twice_distance_dvd_of_band {n e : ℕ} (he : 0 < e) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, (σ i).val = i.val + e ∨ i.val = (σ i).val + e) : 2*e ∣ n := by
  by_contra hd
  have hm : 0 < e+e := by omega
  have hm' : ¬ (e+e) ∣ n := by simpa [two_mul] using hd
  have hz : 0 < n % (e+e) := Nat.pos_of_ne_zero (fun h => hm' (Nat.dvd_of_mod_eq_zero h))
  have hlt := Nat.mod_lt n hm
  have hn := Nat.mod_add_div n (e+e)
  rw [Nat.mul_comm (e+e)] at hn
  let r := n % (e+e) - e
  have hr : r < e := by dsimp [r]; omega
  have hx : r + n/(e+e)*(e+e) < n := by dsimp [r]; omega
  have h := forced_forward σ hσ hr (n/(e+e)) hx
  have hb := (σ ⟨r + n/(e+e)*(e+e), hx⟩).isLt
  dsimp [r] at h hb; omega

private theorem band_iff {n e : ℕ} (i j : Fin n) :
    Int.natAbs ((i.val : ℤ) - j.val) = e ↔ j.val = i.val + e ∨ i.val = j.val + e := by
  omega

/-- The permanent of the zero-one band vanishes if its distance does not divide
the order an even number of times. -/
theorem band_permanent_zero {n e : ℕ} (he : 0 < e) (hn : ¬2*e ∣ n) :
    matrixPerm (toeplitzMatrix n (fun j => if j = e then 1 else 0)) = 0 := by
  classical
  unfold matrixPerm
  apply Finset.sum_eq_zero
  intro σ _
  have bad : ∃ i, Int.natAbs (((i : Fin n).val : ℤ) - (σ i).val) ≠ e := by
    by_contra! h
    exact hn (twice_distance_dvd_of_band he σ (fun i => (band_iff i _).mp (h i)))
  obtain ⟨i,hi⟩ := bad
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [toeplitzMatrix,hi]

private theorem exists_band_perm {n e : ℕ} (hn : 2*e ∣ n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, (τ i).val = i.val + e ∨ i.val = (τ i).val + e := by
  obtain ⟨k,hk⟩ := hn
  have hn' : n = k*(e+e) := by rw [hk,two_mul,Nat.mul_comm]
  clear hk
  subst n
  let E : Fin k × Fin (e+e) ≃ Fin (k*(e+e)) := finProdFinEquiv
  let T : Equiv.Perm (Fin k × Fin (e+e)) := (Equiv.refl (Fin k)).prodCongr finAddFlip
  refine ⟨E.symm.trans (T.trans E), ?_⟩
  intro i
  obtain ⟨⟨b,⟨r,hr⟩⟩,rfl⟩ := E.surjective i
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change (finAddFlip (⟨r,hr⟩ : Fin (e+e))).val + (e+e)*b.val = r+(e+e)*b.val+e ∨
    r+(e+e)*b.val = (finAddFlip (⟨r,hr⟩ : Fin (e+e))).val + (e+e)*b.val+e
  by_cases h : r < e
  · rw [finAddFlip_apply_mk_left h]; left; simp only; omega
  · rw [finAddFlip_apply_mk_right (Nat.le_of_not_gt h) hr]; right; simp only; omega

private theorem forced_image {n e : ℕ} (he : 0 < e) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, (σ i).val = i.val + e ∨ i.val = (σ i).val + e) (i : Fin n) :
    (σ i).val = if i.val%(e+e)<e then i.val+e else i.val-e := by
  let m := e+e
  let k := i.val/m
  let r := i.val%m
  have hm : 0 < m := by dsimp [m]; omega
  have hi : r+k*m=i.val := by simpa [r,k,Nat.mul_comm] using Nat.mod_add_div i.val m
  have hr : r < m := Nat.mod_lt i.val hm
  by_cases ht : r<e
  · rw [if_pos ht]
    have hx : r+k*(e+e)<n := hi.trans_lt i.isLt
    have h := forced_forward σ hσ ht k hx
    have hj : (⟨r+k*(e+e),hx⟩ : Fin n) = i := Fin.ext hi
    rwa [hj,hi] at h
  · rw [if_neg ht]
    let s := r-e
    have hs : s<e := by dsimp [s,m] at *; omega
    have hx : s+k*m<n := by have := i.isLt; dsimp [s]; omega
    let j : Fin n := ⟨s+k*m,hx⟩
    have hsym (x : Fin n) :
        (σ.symm x).val = x.val+e ∨ x.val = (σ.symm x).val+e := by
      simpa only [Equiv.apply_symm_apply, or_comm] using (hσ (σ.symm x)).symm
    have h : (σ.symm j).val = j.val+e := forced_forward σ.symm hsym hs k hx
    have hji : j.val+e=i.val := by dsimp [j,s]; omega
    have hEq : σ.symm j=i := Fin.ext (h.trans hji)
    rw [← hEq, Equiv.apply_symm_apply]
    omega

/-- A single positive distance permits exactly one permutation if the order is
a multiple of twice that distance, and none otherwise. -/
theorem band_permanent (n e : ℕ) (he : 0 < e) :
    matrixPerm (toeplitzMatrix n (fun j => if j = e then 1 else 0)) =
      if 2*e ∣ n then 1 else 0 := by
  classical
  by_cases hn : 2*e ∣ n
  · rw [if_pos hn]
    obtain ⟨τ,hτ⟩ := exists_band_perm hn
    unfold matrixPerm
    rw [Finset.sum_eq_single τ]
    · apply Finset.prod_eq_one
      intro i _
      simp [toeplitzMatrix, (band_iff i _).mpr (hτ i)]
    · intro σ _ hne
      have bad : ∃ i, Int.natAbs (((i : Fin n).val : ℤ) - (σ i).val) ≠ e := by
        by_contra! h
        apply hne
        ext i
        exact (forced_image he σ (fun j => (band_iff j _).mp (h j)) i).trans
          (forced_image he τ hτ i).symm
      obtain ⟨i,hi⟩ := bad
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [toeplitzMatrix,hi]
    · simp
  · rw [if_neg hn]
    exact band_permanent_zero he hn

theorem strip_leading_term (m d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (z : ℤ) (C : ℕ → ℕ → ℤ)
    (htop : ∀ j, 0 < j → C j (m+1) = if 2*j ∣ m+1 then 1 else 0)
    (hzero : ∀ j k, 0 < j →
      m+1 - min ((m+1)%(2*j)) (2*j-(m+1)%(2*j)) < k → C j k = 0) :
    let lower (j : ℕ) := ∑ k ∈ range (min m
      (m+1 - min ((m+1)%(2*j)) (2*j-(m+1)%(2*j)))), z^k * C j (k+1)
    (0 ≤ ∑ k ∈ range (m+1), z^k * (C d (k+1) - C e (k+1))) ↔
      lower e + (if 2*e ∣ m+1 then z^m else 0) ≤
      lower d + (if 2*d ∣ m+1 then z^m else 0) := by
  let U (j : ℕ) := m+1 - min ((m+1)%(2*j)) (2*j-(m+1)%(2*j))
  have trunc (j : ℕ) (hj : 0 < j) : (∑ k ∈ range m, z^k*C j (k+1)) =
      ∑ k ∈ range (min m (U j)), z^k*C j (k+1) := by
    symm
    apply sum_subset (range_mono (min_le_left _ _))
    intro k hk hbad
    simp only [mem_range] at hk hbad
    have hu : U j < k+1 := by omega
    rw [hzero j _ hj hu, mul_zero]
  dsimp only
  rw [sum_range_succ]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,trunc d hd,trunc e he,htop d hd,htop e he]
  change _ ↔ (∑ k ∈ range (min m (U e)), _) + _ ≤
    (∑ k ∈ range (min m (U d)), _) + _
  split_ifs <;> simp only [mul_zero, mul_one] <;> omega

private theorem div_mod_lex_lt {b x q r : ℕ} (hb : 0 < b) (hr : r < b) :
    x < b * q + r ↔ x / b < q ∨ x / b = q ∧ x % b < r := by
  have hx := Nat.div_add_mod x b
  have hrem := Nat.mod_lt x hb
  constructor
  · intro h
    rcases lt_trichotomy (x / b) q with hq | hq | hq
    · exact Or.inl hq
    · have hprod := congrArg (b * ·) hq
      exact Or.inr ⟨hq, by omega⟩
    · have hprod := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at hprod
      omega
  · rintro (hq | ⟨hq, hxr⟩)
    · have hprod := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at hprod
      omega
    · have hprod := congrArg (b * ·) hq
      omega

private theorem div_mod_mul_add {b q r : ℕ} (hb : 0 < b) (hr : r < b) :
    (b * q + r) / b = q ∧ (b * q + r) % b = r := by
  rw [Nat.mul_add_div hb, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, add_zero]
  exact ⟨rfl, rfl⟩

theorem card_dark_band_vertices (n e : ℕ) (he : 0 < e) :
    ((univ : Finset (Fin n)).filter (fun i => e ≤ i.val % (2 * e))).card =
      n / (2 * e) * e + (n % (2 * e) - e) := by
  let b := 2 * e
  let q := n / b
  let r := n % b
  let C := e * q + (r - e)
  let D : Finset (Fin n) := univ.filter fun i => e ≤ i.val % b
  have hb : 0 < b := by dsimp [b]; omega
  have hr : r < b := Nat.mod_lt n hb
  have hr' : r - e < e := by dsimp [b] at hr; omega
  have hn : b * q + r = n := Nat.div_add_mod n b
  let encode (t : ℕ) := b * (t / e) + (e + t % e)
  let decode (x : ℕ) := e * (x / b) + (x % b - e)
  have hencode (t : ℕ) :
      encode t / b = t / e ∧ encode t % b = e + t % e := by
    have ht := Nat.mod_lt t he
    exact div_mod_mul_add hb (by dsimp [b]; omega)
  have hdecode (x : ℕ) :
      decode x / e = x / b ∧ decode x % e = x % b - e := by
    have hx : x % b < 2 * e := Nat.mod_lt x hb
    exact div_mod_mul_add he (by omega)
  have hencode_lt (t : ℕ) (ht : t < C) : encode t < n := by
    rw [← hn]
    apply (div_mod_lex_lt hb hr).mpr
    rw [(hencode t).1, (hencode t).2]
    rcases (div_mod_lex_lt he hr').mp ht with hq | ⟨hq, ht'⟩
    · exact Or.inl hq
    · exact Or.inr ⟨hq, by omega⟩
  have hdecode_lt (x : ℕ) (hx : x < n) (hd : e ≤ x % b) : decode x < C := by
    apply (div_mod_lex_lt he hr').mpr
    rw [(hdecode x).1, (hdecode x).2]
    rw [← hn] at hx
    rcases (div_mod_lex_lt hb hr).mp hx with hq | ⟨hq, hx'⟩
    · exact Or.inl hq
    · exact Or.inr ⟨hq, by omega⟩
  have hdark (x : D) : e ≤ x.val.val % b := (Finset.mem_filter.mp x.property).2
  let equiv : Fin C ≃ D :=
    { toFun := fun t =>
        ⟨⟨encode t.val, hencode_lt t.val t.isLt⟩,
          Finset.mem_filter.mpr ⟨mem_univ _, by
            change e ≤ encode t.val % b
            rw [(hencode t.val).2]
            omega⟩⟩
      invFun := fun x => ⟨decode x.val.val, hdecode_lt x.val.val x.val.isLt (hdark x)⟩
      left_inv := fun t => Fin.ext (by
        change decode (encode t.val) = t.val
        simpa only [decode, (hencode t.val).1, (hencode t.val).2, Nat.add_sub_cancel_left] using
          Nat.div_add_mod t.val e)
      right_inv := fun x => Subtype.ext (Fin.ext (by
        change encode (decode x.val.val) = x.val.val
        have hd := hdark x
        dsimp only [encode]
        rw [(hdecode x.val.val).1, (hdecode x.val.val).2,
          Nat.add_sub_of_le hd, Nat.div_add_mod])) }
  have hc := (Fintype.card_congr equiv).symm
  rw [Fintype.card_fin, Fintype.card_coe] at hc
  simpa only [D, C, q, r, b, Nat.mul_comm e (n / (2 * e))] using hc

private theorem dark_add_band (e x : ℕ) (he : 0 < e) :
    e ≤ (x + e) % (2 * e) ↔ x % (2 * e) < e := by
  have hre := Nat.mod_lt x (show 0 < 2 * e by omega)
  have hmod : (x + e) % (2 * e) = (x % (2 * e) + e) % (2 * e) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show e < 2 * e by omega)]
  rw [hmod]
  by_cases hx : x % (2 * e) < e
  · rw [Nat.mod_eq_of_lt (show x % (2 * e) + e < 2 * e by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (show 2 * e ≤ x % (2 * e) + e by omega),
      Nat.mod_eq_of_lt (show x % (2 * e) + e - 2 * e < 2 * e by omega)]
    omega

private theorem dark_of_light_of_band {e i j : ℕ} (he : 0 < e)
    (hband : Int.natAbs ((i : ℤ) - j) = e) (hi : i % (2 * e) < e) :
    e ≤ j % (2 * e) := by
  have h : j = i + e ∨ i = j + e := by omega
  rcases h with rfl | h
  · exact (dark_add_band e i he).mpr hi
  · by_contra! hj
    have hd := (dark_add_band e j he).mpr hj
    rw [← h] at hd
    omega

private theorem twice_dark_count_eq (n e : ℕ) (he : 0 < e) :
    2 * (n / (2 * e) * e + (n % (2 * e) - e)) =
      n - min (n % (2 * e)) (2 * e - n % (2 * e)) := by
  let r := n % (2 * e)
  have hr : r < 2 * e := Nat.mod_lt _ (by omega)
  have hn : 2 * (n / (2 * e) * e) + r = n := by
    calc
      _ = n / (2 * e) * (2 * e) + r := by ac_rfl
      _ = n := Nat.div_add_mod' n (2 * e)
  change 2 * (n / (2 * e) * e + (r - e)) = n - min r (2 * e - r)
  by_cases h : r ≤ e
  · rw [min_eq_left (by omega : r ≤ 2 * e - r)]
    omega
  · rw [min_eq_right (by omega : 2 * e - r ≤ r)]
    omega

theorem exists_band_marking_at_support_bound (n e : ℕ) (he : 0 < e) :
    ∃ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)), Function.Involutive σ ∧
      S.card = n - min (n % (2 * e)) (2 * e - n % (2 * e)) ∧
      ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e := by
  let dark (i : Fin n) : Prop := e ≤ i.val % (2 * e)
  let D := (univ : Finset (Fin n)).filter dark
  let p (i : Fin n) : Fin n :=
    if dark i then ⟨i.val - e, (Nat.sub_le _ _).trans_lt i.isLt⟩
    else if h : i.val + e < n then ⟨i.val + e, h⟩ else i
  have hge (i : Fin n) (hi : dark i) : e ≤ i.val :=
    hi.trans (Nat.mod_le _ _)
  have hpd (i : Fin n) (hi : dark i) : (p i).val = i.val - e := by
    simp [p, hi]
  have hpl (i : Fin n) (hi : ¬ dark i) (hfit : i.val + e < n) :
      (p i).val = i.val + e := by
    simp [p, hi, hfit]
  have hlight (i : Fin n) (hi : dark i) : ¬ dark (p i) := by
    change ¬ e ≤ (p i).val % (2 * e)
    rw [hpd i hi]
    apply not_le.mpr
    apply (dark_add_band e (i.val - e) he).mp
    rwa [Nat.sub_add_cancel (hge i hi)]
  have hp : Function.Involutive p := by
    intro i
    by_cases hi : dark i
    · have hfit : (p i).val + e < n := by
        rw [hpd i hi, Nat.sub_add_cancel (hge i hi)]
        exact i.isLt
      apply Fin.ext
      rw [hpl (p i) (hlight i hi) hfit, hpd i hi, Nat.sub_add_cancel (hge i hi)]
    · by_cases hfit : i.val + e < n
      · have hd : dark (p i) := by
          change e ≤ (p i).val % (2 * e)
          rw [hpl i hi hfit]
          exact (dark_add_band e i.val he).mpr (lt_of_not_ge hi)
        apply Fin.ext
        rw [hpd (p i) hd, hpl i hi hfit, Nat.add_sub_cancel]
      · have hfixed : p i = i := by simp [p, hi, hfit]
        simp only [hfixed]
  let σ : Equiv.Perm (Fin n) := ⟨p, p, hp, hp⟩
  have hdisj : Disjoint D (D.image σ) := by
    apply Finset.disjoint_left.mpr
    intro i hi himage
    obtain ⟨j, hj, hjval⟩ := Finset.mem_image.mp himage
    change p j = i at hjval
    have hl := hlight j (Finset.mem_filter.mp hj).2
    rw [hjval] at hl
    exact hl (Finset.mem_filter.mp hi).2
  have hdist (i : Fin n) (hi : i ∈ D) :
      Int.natAbs ((i.val : ℤ) - (p i).val) = e := by
    have hd := (Finset.mem_filter.mp hi).2
    have hi' := hge i hd
    rw [hpd i hd]
    omega
  refine ⟨σ, D ∪ D.image σ, hp, ?_, ?_⟩
  · have hD : D.card = n / (2 * e) * e + (n % (2 * e) - e) :=
      card_dark_band_vertices n e he
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ σ.injective,
      ← two_mul, hD, twice_dark_count_eq n e he]
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hdist i hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      change Int.natAbs (((p j).val : ℤ) - (p (p j)).val) = e
      rw [hp j]
      have hd := hdist j hj
      omega

/-- An exact comparison using the leading term and the remaining supported degrees. -/
theorem exchange_lower_criterion (m d e : ℕ) (f : ℕ → ℕ)
    (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) (hw : f e < f d) :
    let A := toeplitzMatrix (m+1) (fun j => if j=d then f e else f j)
    let z := (f d : ℤ) - f e
    let C (b k : ℕ) : ℤ := ∑ σ : Equiv.Perm (Fin (m+1)),
      ∑ S ∈ (univ : Finset (Fin (m+1))).powersetCard k,
        if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = b then
          ∏ i ∈ Sᶜ, A i (σ i) else 0
    let lower (b : ℕ) := ∑ k ∈ range (min m
      (m+1 - min ((m+1)%(2*b)) (2*b-(m+1)%(2*b)))), z^k * C b (k+1)
    matrixPerm (toeplitzMatrix (m+1) (f ∘ Equiv.swap d e)) ≤ matrixPerm (toeplitzMatrix (m+1) f) ↔
      lower e + (if 2*e ∣ m+1 then z^m else 0) ≤
      lower d + (if 2*d ∣ m+1 then z^m else 0) := by
  classical

  let bandMinorSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e k : ℕ) : ℤ :=
    ∑ σ : Equiv.Perm (Fin n), ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
        ∏ i ∈ Sᶜ, A i (σ i) else 0

  have bandMinorSum_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : ℕ) :
      bandMinorSum A e 0 = matrixPerm A := by
    simp [bandMinorSum, matrixPerm]

  have matrixPerm_band_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
      (e : ℕ) (z : ℤ) :
      matrixPerm (fun i j => A i j + z * (if Int.natAbs ((i.val : ℤ) - j.val) = e then 1 else 0)) =
        ∑ k ∈ range (n + 1), z ^ k * bandMinorSum A e k := by
    classical
    let D (i j : Fin n) : ℤ := if Int.natAbs ((i.val : ℤ) - j.val) = e then 1 else 0
    have hterm (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
        (∏ i ∈ S, D i (σ i)) * ∏ i ∈ Sᶜ, A i (σ i) =
          if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
            ∏ i ∈ Sᶜ, A i (σ i) else 0 := by
      by_cases h : ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e
      · rw [if_pos h, Finset.prod_eq_one (fun i hi => if_pos (h i hi)), one_mul]
      · rw [if_neg h]
        push Not at h
        obtain ⟨i, hi, hd⟩ := h
        rw [Finset.prod_eq_zero hi (show D i (σ i) = 0 from if_neg hd), zero_mul]
    calc
      _ = ∑ k ∈ range (n + 1), z ^ k * ∑ σ : Equiv.Perm (Fin n),
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
              (∏ i ∈ S, D i (σ i)) * ∏ i ∈ Sᶜ, A i (σ i) := by
        unfold matrixPerm
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        change (∏ i, (A i (σ i) + z * D i (σ i))) = _
        rw [funext fun i : Fin n => add_comm (A i (σ i)) (z * D i (σ i)),
          Finset.prod_add, Finset.sum_powerset]
        simp only [Finset.card_univ, Fintype.card_fin, ← Finset.compl_eq_univ_sdiff]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2, mul_assoc]
      _ = _ := by simp only [bandMinorSum, hterm]

  have toeplitz_swap_difference (n : ℕ) (f : ℕ → ℕ) {d e : ℕ} (hne : d ≠ e) :
      let A := toeplitzMatrix n (fun j => if j = d then f e else f j)
      let z := (f d : ℤ) - f e
      matrixPerm (toeplitzMatrix n f) -
          matrixPerm (toeplitzMatrix n (f ∘ Equiv.swap d e)) =
        z * ∑ k ∈ range n, z ^ k * (bandMinorSum A d (k + 1) - bandMinorSum A e (k + 1)) := by
    let base (j : ℕ) := if j = d then f e else f j
    let A := toeplitzMatrix n base
    let z := (f d : ℤ) - f e
    have hOriginal : toeplitzMatrix n f =
        fun i j => A i j + z * (if Int.natAbs ((i.val : ℤ) - j.val) = d then 1 else 0) := by
      funext i j
      let t := Int.natAbs ((i.val : ℤ) - j.val)
      change (f t : ℤ) = (base t : ℤ) + z * (if t = d then 1 else 0)
      by_cases ht : t = d
      · simp [base, z, ht]
      · simp [base, ht]
    have hSwapped : toeplitzMatrix n (f ∘ Equiv.swap d e) =
        fun i j => A i j + z * (if Int.natAbs ((i.val : ℤ) - j.val) = e then 1 else 0) := by
      funext i j
      let t := Int.natAbs ((i.val : ℤ) - j.val)
      change (f (Equiv.swap d e t) : ℤ) =
        (base t : ℤ) + z * (if t = e then 1 else 0)
      by_cases htd : t = d
      · simp [base, htd, hne]
      · by_cases hte : t = e
        · simp [base, z, hte]
        · simp [Equiv.swap_apply_of_ne_of_ne htd hte, base, htd, hte]
    change matrixPerm (toeplitzMatrix n f) -
        matrixPerm (toeplitzMatrix n (f ∘ Equiv.swap d e)) =
      z * ∑ k ∈ range n, z ^ k * (bandMinorSum A d (k + 1) - bandMinorSum A e (k + 1))
    calc
      _ = ∑ k ∈ range (n + 1), z ^ k * (bandMinorSum A d k - bandMinorSum A e k) := by
        rw [hOriginal, hSwapped, matrixPerm_band_add, matrixPerm_band_add, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
      _ = _ := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, bandMinorSum_zero, sub_self, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', mul_assoc]

  have toeplitz_swap_le_iff_weighted_minor_sum_nonneg (n : ℕ) (f : ℕ → ℕ) {d e : ℕ}
      (hne : d ≠ e) (hweight : f e < f d) :
      let A := toeplitzMatrix n (fun j => if j = d then f e else f j)
      let z := (f d : ℤ) - f e
      matrixPerm (toeplitzMatrix n (f ∘ Equiv.swap d e)) ≤ matrixPerm (toeplitzMatrix n f) ↔
        0 ≤ ∑ k ∈ range n, z ^ k * (bandMinorSum A d (k + 1) - bandMinorSum A e (k + 1)) := by
    dsimp only
    have hz : 0 < (f d : ℤ) - f e := sub_pos.mpr (by exact_mod_cast hweight)
    rw [← sub_nonneg, toeplitz_swap_difference n f hne, mul_nonneg_iff_of_pos_left hz]

  have bandMinorSum_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : ℕ) (he : 0 < e) :
      bandMinorSum A e n = if 2*e ∣ n then 1 else 0 := by
    classical
    rw [← band_permanent n e he]
    change (∑ σ : Equiv.Perm (Fin n), _) = ∑ σ : Equiv.Perm (Fin n), _
    apply sum_congr rfl
    intro σ _
    have hcard : (univ : Finset (Fin n)).powersetCard n = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin n))
    rw [hcard, sum_singleton]
    by_cases hall : ∀ i : Fin n, Int.natAbs ((i.val : ℤ) - (σ i).val) = e
    · simp [toeplitzMatrix, hall]
    · have hi : ∃ i : Fin n, Int.natAbs ((i.val : ℤ) - (σ i).val) ≠ e := by push Not at hall; exact hall
      obtain ⟨i,hi⟩ := hi
      have hzero : (∏ j, toeplitzMatrix n (fun t => if t=e then 1 else 0) j (σ j)) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [toeplitzMatrix,hi])
      simp [hall,hzero]

  have bandMinorSum_eq_zero_of_twice_dark_count_lt {n : ℕ}
      (A : Matrix (Fin n) (Fin n) ℤ) {e k : ℕ} (he : 0 < e)
      (hk : 2 * (n / (2 * e) * e + (n % (2 * e) - e)) < k) :
      bandMinorSum A e k = 0 := by
    let dark (i : Fin n) : Prop := e ≤ i.val % (2 * e)
    let D := (univ : Finset (Fin n)).filter dark
    have hD : D.card = n / (2 * e) * e + (n % (2 * e) - e) := card_dark_band_vertices n e he
    unfold bandMinorSum
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun S hS => ?_
    apply if_neg
    intro hband
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hd : (S.filter dark).card ≤ D.card := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hl : (S.filter fun i => ¬ dark i).card ≤ D.card := by
      apply Finset.card_le_card_of_injOn σ _ σ.injective.injOn
      intro i hi
      obtain ⟨hiS, hil⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨mem_univ _, dark_of_light_of_band he (hband i hiS)
        (lt_of_not_ge hil)⟩
    have hs := Finset.card_filter_add_card_filter_not (s := S) dark
    omega

  have bandMinorSum_eq_zero_of_support_bound {n : ℕ}
      (A : Matrix (Fin n) (Fin n) ℤ) {e k : ℕ} (he : 0 < e)
      (hk : n - min (n % (2 * e)) (2 * e - n % (2 * e)) < k) :
      bandMinorSum A e k = 0 := by
    apply bandMinorSum_eq_zero_of_twice_dark_count_lt A he
    rwa [twice_dark_count_eq n e he]

  let A := toeplitzMatrix (m+1) (fun j => if j=d then f e else f j)
  let C := fun b k => bandMinorSum A b k
  have sign := toeplitz_swap_le_iff_weighted_minor_sum_nonneg (m+1) f hne hw
  dsimp only at sign
  exact sign.trans (strip_leading_term m d e hd he ((f d : ℤ)-f e) C
    (fun j hj => bandMinorSum_top A j hj)
    (fun j k hj hk => bandMinorSum_eq_zero_of_support_bound A hj hk))

/-
# The near-band exchange for A085807 at order seven

The Ryser formula proof is adapted from the merged reduction `oeis-a085807.R1`
(Left to Solve PR #39174), which credits the proof in `proofs/mo-513259.lean`.
-/

namespace A085807Seven

open Finset OMA.S_oeis_a085807

private theorem matrixPerm_eq_ryser {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixPerm A = ∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ (n - s.card) * ∏ i, ∑ j ∈ s, A i j := by
  classical
  let S (j : Fin n) : Finset (Fin n → Fin n) := univ.filter fun f => ∀ i, f i ≠ j
  let w (f : Fin n → Fin n) := ∏ i, A i (f i)
  have good (f : Fin n → Fin n) :
      f ∈ (univ.inf (fun j => (S j)ᶜ)) ↔ Function.Surjective f := by
    simp [S, Finset.mem_inf, Function.Surjective]
  have avoid (t : Finset (Fin n)) : t.inf S = Fintype.piFinset (fun _ : Fin n => tᶜ) := by
    ext f
    simp only [Finset.mem_inf, S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
    constructor
    · intro h i hi
      exact h (f i) hi i rfl
    · intro h j hj i he
      exact h i (he ▸ hj)
  calc
    _ = ∑ f ∈ (univ.inf (fun j => (S j)ᶜ)), w f := by
      unfold matrixPerm
      apply sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
      · intro σ _; exact (good _).mpr σ.surjective
      · intro σ _ τ _ h; exact Equiv.ext (congrFun h)
      · intro f hf
        have hb := (Finite.surjective_iff_bijective).mp ((good _).mp hf)
        exact ⟨Equiv.ofBijective f hb, mem_univ _, rfl⟩
      · intros; rfl
    _ = ∑ t ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ t.card • ∑ f ∈ t.inf S, w f :=
      inclusion_exclusion_sum_inf_compl _ _ _
    _ = _ := by
      apply sum_bij (fun t _ => tᶜ)
      · intros; simp
      · intro t _ s _ h; simpa using congrArg (fun v : Finset (Fin n) => vᶜ) h
      · intro s _; exact ⟨sᶜ, by simp, compl_compl s⟩
      · intro t _
        have hc : t.card ≤ n := by simpa using card_le_univ t
        rw [avoid, show (∑ f ∈ Fintype.piFinset (fun _ : Fin n => tᶜ), w f) =
          ∏ i, ∑ j ∈ tᶜ, A i j from sum_prod_piFinset _ _]
        simp [Finset.card_compl, Nat.sub_sub_self hc]

private theorem matrixPerm_eq_ryserList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixPerm A =
      let rows := List.finRange n
      (rows.sublists.map fun s =>
        (-1 : ℤ) ^ (n - s.length) * (rows.map fun i => (s.map (A i)).sum).prod).sum := by
  classical
  rw [matrixPerm_eq_ryser]
  let rows := List.finRange n
  let subsets := rows.sublists
  have hn : rows.Nodup := List.nodup_finRange n
  have hp : subsets.Nodup := List.nodup_sublists.mpr hn
  have hu : rows.toFinset = univ := by ext i; simp [rows]
  change _ = (subsets.map (fun s =>
    (-1 : ℤ) ^ (n - s.length) * (rows.map fun i => (s.map (A i)).sum).prod)).sum
  rw [← List.sum_toFinset _ hp]
  symm
  apply sum_bij (fun s _ => s.toFinset)
  · intro s _
    exact mem_powerset.mpr (subset_univ _)
  · intro s hs t ht he
    have hs' := List.mem_sublists.mp (List.mem_toFinset.mp hs)
    have ht' := List.mem_sublists.mp (List.mem_toFinset.mp ht)
    exact (hn.perm_iff_eq_of_sublist hs' ht').mp
      (List.perm_of_nodup_nodup_toFinset_eq (hn.sublist hs') (hn.sublist ht') he)
  · intro s _
    refine ⟨rows.filter (· ∈ s), ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_sublists.mpr List.filter_sublist)
    · ext i
      simp [rows]
  · intro s hs
    have hs' := List.mem_sublists.mp (List.mem_toFinset.mp hs)
    simp only [← hu, List.toFinset_card_of_nodup (hn.sublist hs'),
      List.prod_toFinset _ hn, List.sum_toFinset _ (hn.sublist hs')]

private theorem weight_encoding (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hbij : Set.BijOn f (Set.Ico 1 7) (Set.Ico 1 7)) :
    ∃ ws ∈ ([1, 2, 3, 4, 5, 6] : List ℕ).permutations',
      ∀ k < 7, (0 :: ws).getD k 0 = f k := by
  let ws := List.ofFn fun i : Fin 6 => f (i.val + 1)
  have inside (i : Fin 6) : i.val + 1 ∈ Set.Ico 1 7 := by
    have hi := i.isLt
    exact ⟨by omega, by omega⟩
  refine ⟨ws, List.mem_permutations'.mpr ?_, ?_⟩
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · apply List.nodup_ofFn_ofInjective
      intro i j hij
      exact Fin.ext (Nat.add_right_cancel (hbij.injOn (inside i) (inside j) hij))
    · decide
    · ext k
      have hw : k ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) ↔ k ∈ Set.Ico 1 7 := by
        simp [Set.mem_Ico]
        omega
      rw [List.mem_toFinset, List.mem_toFinset, hw]
      simp only [ws, List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl⟩
        exact hbij.mapsTo (inside i)
      · intro hk
        obtain ⟨j, hj, he⟩ := hbij.surjOn hk
        have hj' : 1 ≤ j ∧ j < 7 := hj
        refine ⟨⟨j - 1, by omega⟩, ?_⟩
        change f (j - 1 + 1) = k
        rwa [Nat.sub_add_cancel hj'.1]
  · intro k hk
    cases k with
    | zero => simpa using h0.symm
    | succ k =>
        have hin : k < ws.length := by simp [ws]; omega
        change ws.getD k 0 = f (k + 1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
        change (List.ofFn fun i : Fin 6 => f (i.val + 1))[k]'hin = f (k + 1)
        rw [List.getElem_ofFn]

private theorem toeplitz_congr {f g : ℕ → ℕ} (h : ∀ k < 7, f k = g k) :
    toeplitzMatrix 7 f = toeplitzMatrix 7 g := by
  ext i j
  unfold toeplitzMatrix
  rw [h _ (by have hi := i.isLt; have hj := j.isLt; omega)]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Hypothesis H1 of the parent reduction specialized to order seven.
The certificate uses structurally recursive lists and kernel reduction. -/
theorem swap_at_seven
    (r d : ℕ) (f : ℕ → ℕ) (hd : 1 ≤ d) (hdr : d < r) (hr : r < 7)
    (hnear : 2 * d < 7) (h0 : f 0 = 0)
    (hbij : Set.BijOn f (Set.Ico 1 7) (Set.Ico 1 7))
    (hfixed : ∀ i, r < i → i < 7 → f i = i) (hfd : f d = r)
    (hfdNext : f (d + 1) < r) :
    matrixPerm (toeplitzMatrix 7 (f ∘ Equiv.swap d (d + 1))) ≤
      matrixPerm (toeplitzMatrix 7 f) := by
  let ryserList (A : Matrix (Fin 7) (Fin 7) ℤ) : ℤ :=
    let rows := List.finRange 7
    (rows.sublists.map fun s =>
      (-1 : ℤ) ^ (7 - s.length) * (rows.map fun i => (s.map (A i)).sum).prod).sum
  let weight (ws : List ℕ) (k : ℕ) := (0 :: ws).getD k 0
  -- Each block fixes the two bands, the top movable weight, and one free position.
  let block (d r x : ℕ) : Bool :=
    ([1, 2, 3, 4, 5, 6] : List ℕ).permutations'.all fun ws =>
      let f := weight ws
      let free := if d = 1 then 2 else 1
      if f d == r && f free == x && f (d + 1) < r &&
        (List.range' (r + 1) (6 - r)).all (fun k => f k == k) then
        decide (ryserList (toeplitzMatrix 7 (f ∘ Equiv.swap d (d + 1))) ≤
          ryserList (toeplitzMatrix 7 f))
      else true
  suffices checked : ∀ b t x : ℕ, 1 ≤ b → b ≤ 3 → b < t → t ≤ 6 →
      1 ≤ x → x ≤ 6 → block b t x = true by
    obtain ⟨ws, hmem, hws⟩ := weight_encoding f h0 hbij
    change ∀ k < 7, weight ws k = f k at hws
    let free := if d = 1 then 2 else 1
    have hf : free ∈ Set.Ico 1 7 := by
      change 1 ≤ free ∧ free < 7
      dsimp only [free]
      split_ifs <;> omega
    have hx : f free ∈ Set.Ico 1 7 := hbij.mapsTo hf
    have hx' : 1 ≤ f free ∧ f free < 7 := hx
    have hb := checked d r (f free) hd (by omega) hdr (by omega) hx'.1 (by omega)
    unfold block at hb
    have hcase := List.all_eq_true.mp hb ws hmem
    change (if weight ws d == r && weight ws free == f free && weight ws (d + 1) < r &&
      (List.range' (r + 1) (6 - r)).all (fun k => weight ws k == k) then _ else true) = true at hcase
    have hfix : (List.range' (r + 1) (6 - r)).all (fun k => weight ws k == k) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      have hk' := List.mem_range'_1.mp hk
      have hk7 : k < 7 := by omega
      exact beq_iff_eq.mpr ((hws k hk7).trans (hfixed k (by omega) hk7))
    have hle : ryserList (toeplitzMatrix 7 (weight ws ∘ Equiv.swap d (d + 1))) ≤
        ryserList (toeplitzMatrix 7 (weight ws)) := by
      simpa [hws d (by omega), hws free hf.2, hws (d + 1) (by omega), hfd, hfdNext, hfix] using hcase
    have hswap (k : ℕ) (hk : k < 7) : Equiv.swap d (d + 1) k < 7 := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    have hcomp : ∀ k < 7, (weight ws ∘ Equiv.swap d (d + 1)) k =
        (f ∘ Equiv.swap d (d + 1)) k := fun k hk => hws _ (hswap k hk)
    rw [← toeplitz_congr hws, ← toeplitz_congr hcomp,
      matrixPerm_eq_ryserList, matrixPerm_eq_ryserList]
    exact hle
  intro b t x h₁ h₂ h₃ h₄ h₅ h₆
  interval_cases b <;> interval_cases t <;> interval_cases x <;> decide +kernel

end A085807Seven

/-- The farther band alone has a perfect matching. Lower degrees must absorb its leading term. -/
def H1 : Prop :=
  ∀ (m r d : ℕ) (f : ℕ → ℕ), 7 < m+1 → 1 ≤ d → d < r → r < m+1 →
    2*d < m+1 → f 0 = 0 → Set.BijOn f (Set.Ico 1 (m+1)) (Set.Ico 1 (m+1)) →
    (∀ i, r < i → i < m+1 → f i = i) → f d = r → f (d+1) < r →
    2*(d+1) ∣ m+1 → ¬ 2*d ∣ m+1 →
    let A := toeplitzMatrix (m+1) (fun j => if j=d then f (d+1) else f j)
    let z := (f d : ℤ) - f (d+1)
    let C (b k : ℕ) : ℤ := ∑ σ : Equiv.Perm (Fin (m+1)),
      ∑ S ∈ (univ : Finset (Fin (m+1))).powersetCard k,
        if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = b then
          ∏ i ∈ Sᶜ, A i (σ i) else 0
    let lower (b : ℕ) := ∑ k ∈ range (min m
      (m+1 - min ((m+1)%(2*b)) (2*b-(m+1)%(2*b)))), z^k * C b (k+1)
    lower (d+1) + z^m ≤ lower d

/-- In all other orders the leading terms cancel or favor the nearer band. -/
def H2 : Prop :=
  ∀ (m r d : ℕ) (f : ℕ → ℕ), 7 < m+1 → 1 ≤ d → d < r → r < m+1 →
    2*d < m+1 → f 0 = 0 → Set.BijOn f (Set.Ico 1 (m+1)) (Set.Ico 1 (m+1)) →
    (∀ i, r < i → i < m+1 → f i = i) → f d = r → f (d+1) < r →
    ¬ (2*(d+1) ∣ m+1 ∧ ¬ 2*d ∣ m+1) →
    let A := toeplitzMatrix (m+1) (fun j => if j=d then f (d+1) else f j)
    let z := (f d : ℤ) - f (d+1)
    let C (b k : ℕ) : ℤ := ∑ σ : Equiv.Perm (Fin (m+1)),
      ∑ S ∈ (univ : Finset (Fin (m+1))).powersetCard k,
        if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = b then
          ∏ i ∈ Sᶜ, A i (σ i) else 0
    let lower (b : ℕ) := ∑ k ∈ range (min m
      (m+1 - min ((m+1)%(2*b)) (2*b-(m+1)%(2*b)))), z^k * C b (k+1)
    lower (d+1) ≤ lower d + (if 2*d ∣ m+1 ∧ ¬ 2*(d+1) ∣ m+1 then z^m else 0)

theorem main : H1 → H2 → OMA.R_oeis_a085807_R1.H1 := by
  intro h1 h2 n r d f hn hd hdr hr hnear h0 hbij hfix hfd hnext
  cases n with
  | zero => omega
  | succ m =>
    by_cases h7 : m+1=7
    · have : m=6 := by omega
      subst m
      exact A085807Seven.swap_at_seven r d f hd hdr hr hnear h0 hbij hfix hfd hnext
    have hl : 7 < m+1 := by omega
    have hwt : f (d+1) < f d := by omega
    have criterion := exchange_lower_criterion m d (d+1) f hd (by omega) (by omega) hwt
    dsimp only at criterion
    apply criterion.mpr
    by_cases hf : 2*(d+1) ∣ m+1
    · by_cases hd' : 2*d ∣ m+1
      · have h := h2 m r d f hl hd hdr hr hnear h0 hbij hfix hfd hnext (by simp [hf,hd'])
        dsimp only at h
        simpa only [hf,hd',if_true,not_true_eq_false,and_false,if_false,add_zero,
          add_le_add_iff_right] using h
      · have h := h1 m r d f hl hd hdr hr hnear h0 hbij hfix hfd hnext hf hd'
        dsimp only at h
        simpa only [hf,hd',if_true,if_false,add_zero] using h
    · have h := h2 m r d f hl hd hdr hr hnear h0 hbij hfix hfd hnext (by simp [hf])
      dsimp only at h
      simpa only [hf,if_false,add_zero,not_false_eq_true,and_true] using h

end OMA.R_oeis_a085807_R1_H1_R1
