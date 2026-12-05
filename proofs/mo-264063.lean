import OMAStatements.S_mo_264063

open OMA.S_mo_264063
open Finset

namespace MissingLabel

private theorem tooFew (μ : ℕ → ℝ) (k n : ℕ) (S : Finset ℕ) (h : n < S.card) :
    hitAvoid μ k n S = 0 := by
  induction n generalizing S with
  | zero =>
    have hS : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp h)
    simp [hitAvoid, hS]
  | succ n ih =>
    rw [hitAvoid, ih S (by omega), mul_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    rw [ih (S.erase j) (by
      rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hj)]
      omega), mul_zero]

private noncomputable def potential (s : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (-s)

private theorem stepPotential {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (m : ℕ) :
    potential s m ≤ potential s (m+1) * (1 + s / ((m : ℝ) + 1)) := by
  let x : ℝ := (m : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  change x ^ (-s) ≤ ((↑(m+1 : ℕ) : ℝ) + 1) ^ (-s) * (1 + s / x)
  rw [Nat.cast_add, Nat.cast_one]
  change x ^ (-s) ≤ (x+1) ^ (-s) * (1+s/x)
  rw [Real.rpow_neg hx.le, Real.rpow_neg (by linarith : 0 ≤ x+1), inv_mul_eq_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr
  rw [inv_mul_eq_div, ← Real.div_rpow (by linarith) hx.le]
  have h : (x+1)/x = 1 + 1/x := by field_simp
  rw [h]
  simpa [div_eq_mul_inv, mul_comm] using
    rpow_one_add_le_one_add_mul_self (s := 1 / x) (by linarith [show (0 : ℝ) ≤ 1 / x by positivity]) hs hs'

-- If m comparable labels still have to occur, the success probability is at most
-- (m + 1) raised to the power -s. Conditioning on the next draw removes at most one.
private theorem hitBound {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hmass : ∀ T : Finset ℕ, ∑ j ∈ T, μ j ≤ 1) (k : ℕ) (B : Finset ℕ)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (hB : ∀ j ∈ B, s * μ j ≤ μ k)
    (n : ℕ) (S : Finset ℕ) (hk : k ∉ S) :
    hitAvoid μ k n S ≤ potential s (S ∩ B).card := by
  classical
  induction n generalizing S with
  | zero =>
    by_cases h : S = ∅
    · simp [h, hitAvoid, potential]
    · simp only [hitAvoid, if_neg h, potential]
      positivity
  | succ n ih =>
    have hp (m : ℕ) : 0 ≤ potential s m := Real.rpow_nonneg (by positivity) _
    let m := (S ∩ B).card
    let P := potential s m
    let D := μ k * P / (m : ℝ)
    have hrem : 0 ≤ 1 - μ k - ∑ j ∈ S, μ j := by
      have h := hmass (insert k S)
      rw [sum_insert hk] at h
      linarith
    have hterm (j : ℕ) (hj : j ∈ S) :
        μ j * hitAvoid μ k n (S.erase j) ≤ μ j * P + if j ∈ B then D else 0 := by
      have h := ih (S.erase j) (fun hjk => hk (mem_of_mem_erase hjk))
      rw [erase_inter] at h
      by_cases hjB : j ∈ B
      · rw [if_pos hjB]
        have hjI := mem_inter.mpr ⟨hj,hjB⟩
        have hm : 0 < m := Finset.card_pos.mpr ⟨j,hjI⟩
        rw [card_erase_of_mem hjI] at h
        change hitAvoid μ k n (S.erase j) ≤ potential s (m-1) at h
        have hstep := stepPotential hs hs' (m-1)
        have hnat : m-1+1=m := by omega
        rw [hnat, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, hnat] at hstep
        simp only [Nat.cast_one] at hstep
        have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
        calc
          _ ≤ μ j * (P * (1 + s / (m : ℝ))) := mul_le_mul_of_nonneg_left (h.trans hstep) (hμ j)
          _ = μ j * P + (s * μ j) * (P / (m : ℝ)) := by ring
          _ ≤ μ j * P + μ k * (P / (m : ℝ)) := by
            gcongr
            · exact div_nonneg (hp _) hmr.le
            · exact hB j hjB
          _ = _ := by dsimp [D]; ring
      · have hnot : j ∉ S ∩ B := fun hjI => hjB (mem_inter.mp hjI).2
        rw [erase_eq_of_notMem hnot] at h
        simpa [hjB] using mul_le_mul_of_nonneg_left h (hμ j)
    -- Summing the increases for the m possible removals costs at most the
    -- probability mass lost when the forbidden label is drawn.
    have hfees : (∑ j ∈ S, if j ∈ B then D else 0) ≤ μ k * P := by
      rw [← sum_filter]
      have hfilter : S.filter (· ∈ B) = S ∩ B := by ext; simp
      rw [hfilter, sum_const, nsmul_eq_mul]
      change (m : ℝ) * D ≤ μ k * P
      by_cases hm : m = 0
      · simp only [hm, Nat.cast_zero, zero_mul]
        exact mul_nonneg (hμ k) (hp m)
      · exact le_of_eq (by dsimp [D]; field_simp)
    rw [hitAvoid, erase_eq_of_notMem hk]
    calc
      _ ≤ (1 - μ k - ∑ j ∈ S, μ j) * P +
            ∑ j ∈ S, (μ j * P + if j ∈ B then D else 0) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (ih S hk) hrem) (sum_le_sum hterm)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul]
        change _ ≤ P
        linear_combination (norm := ring_nf) hfees
        norm_num


private noncomputable def weight (η : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ (1 + η)

private theorem weight_pos (η : ℝ) (k : ℕ) : 0 < weight η k :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

private theorem summableWeight {η : ℝ} (h : 0 < η) : Summable (weight η) := by
  have hs := (Real.summable_one_div_nat_add_rpow 1 (1+η)).mpr (by linarith)
  have hpos (n : ℕ) : 0 ≤ (n : ℝ)+1 := by positivity
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (1+η))
  simpa only [abs_of_nonneg (hpos _)] using hs

-- In the last k/K positions before k, every weight is at most w(k)/(1-η).
private theorem weightComparison {η : ℝ} {K k j : ℕ} (hη : η ≤ 1)
    (hK : 0 < K) (hrel : η * (K : ℝ) = 2)
    (hj : j ∈ Finset.Ico (k - k / K) k) :
    (1-η) * weight η j ≤ weight η k := by
  let t : ℝ := k + 1
  let u : ℝ := j + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hj
  have h1 : k ≤ j + k / K := by omega
  have h2 : (k / K) * K ≤ k := Nat.div_mul_le_self k K
  have h3 : (t-u) * (K : ℝ) ≤ t := by
    have h1' : (k : ℝ) ≤ (j : ℝ) + ((k / K : ℕ) : ℝ) := by exact_mod_cast h1
    have h2' : ((k / K : ℕ) : ℝ) * (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
    dsimp [t,u]
    nlinarith [mul_le_mul_of_nonneg_right h1' hK'.le]
  have h4 : (1-1/(K : ℝ)) ≤ u/t := by
    apply (le_div_iff₀ ht).mpr
    apply (mul_le_mul_iff_of_pos_right hK').mp
    field_simp
    linarith
  have h5 : η = 2 / (K : ℝ) := (eq_div_iff hK'.ne').mpr hrel
  have h6 : 1-η ≤ (u/t)^2 := by
    rw [h5]
    linear_combination (norm := ring_nf) 2*h4 + sq_nonneg (1-u/t)
    norm_num
  have hu_le : u ≤ t := by dsimp [u,t]; exact_mod_cast Nat.succ_le_succ hhi.le
  have hpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hu ht)
    ((div_le_one ht).mpr hu_le) (show 1+η ≤ (2 : ℝ) by linarith)
  rw [Real.rpow_two, Real.div_rpow hu.le ht.le] at hpow
  change (1-η) * (1 / u ^ (1+η)) ≤ 1 / t ^ (1+η)
  rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos ht _)]
  simpa using (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mp (h6.trans hpow)

private theorem windowSize {K : ℕ} (hK : 0 < K) (k : ℕ) :
    ((k : ℝ)+1) / K ≤ ((Finset.range k ∩ Finset.Ico (k-k/K) k).card : ℝ) + 1 := by
  have h : Finset.Ico (k-k/K) k ⊆ Finset.range k := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  rw [Finset.inter_eq_right.mpr h, Nat.card_Ico, Nat.sub_sub_self (Nat.div_le_self k K)]
  apply (div_le_iff₀ (by exact_mod_cast hK : (0 : ℝ) < K)).mpr
  have H := Nat.lt_mul_div_succ k hK
  rw [Nat.mul_comm] at H
  exact_mod_cast Nat.succ_le_of_lt H

private theorem rateBound {η β Z : ℝ} {K k : ℕ} (hK : 0 < K) (hZ : 0 < Z)
    (hη : η ≤ 1)
    (H : β * (weight η k / Z) ≤
      (((Finset.range k ∩ Finset.Ico (k-k/K) k).card : ℝ)+1) ^ (-(1-η))) :
    β ≤ (Z * (K : ℝ) ^ (1-η)) * ((k : ℝ)+1) ^ (2*η) := by
  let t : ℝ := (k : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have h := H.trans (Real.rpow_le_rpow_of_nonpos (div_pos ht hK')
    (windowSize hK k) (by linarith : -(1-η) ≤ 0))
  change β * (1 / t ^ (1+η) / Z) ≤ (t/(K : ℝ)) ^ (-(1-η)) at h
  rw [Real.rpow_neg (div_nonneg ht.le hK'.le), Real.div_rpow ht.le hK'.le, inv_div] at h
  have hP := Real.rpow_pos_of_pos ht (1+η)
  have hQ := Real.rpow_pos_of_pos ht (1-η)
  calc
    β ≤ (K : ℝ) ^ (1-η) / t ^ (1-η) * (t ^ (1+η) * Z) := by
      calc
        β = (β * (1 / t ^ (1+η) / Z)) * (t ^ (1+η) * Z) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h (mul_nonneg hP.le hZ.le)
    _ = (Z * (K : ℝ) ^ (1-η)) * (t ^ (1+η) / t ^ (1-η)) := by ring
    _ = _ := by rw [← Real.rpow_sub ht]; congr 2; ring


private theorem polyBound (p : Polynomial ℝ) {d : ℕ} (hd : p.natDegree ≤ d)
    {u : ℝ} (hu : 1 ≤ u) :
    p.eval u ≤ (1 + ∑ i ∈ p.support, |p.coeff i|) * u^d := by
  classical
  have hu' : 0 ≤ u := by linarith
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    _ ≤ ∑ i ∈ p.support, |p.coeff i| * u^d := by
      apply Finset.sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hu' _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu
          ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd)) (abs_nonneg _))
    _ ≤ _ := by rw [← sum_mul]; nlinarith [pow_nonneg hu' d]

private theorem cutoff {p : Polynomial ℝ} {d : ℕ} (hd : p.natDegree ≤ d)
    {r C β t : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hrd : r * d = 1/2)
    (ht : 1 ≤ t) (hβ : 1 ≤ β) (hsize : β ≤ C * t^r)
    (hdraw : t - 1 < p.eval (β + Real.log t)) :
    t ≤ ((1 + ∑ i ∈ p.support, |p.coeff i|) * (C + 1/r)^d)^2 + 2 := by
  let A := 1 + ∑ i ∈ p.support, |p.coeff i|
  let L := A * (C + 1/r)^d
  have ht' : 0 < t := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlog : Real.log t ≤ t^r / r := by
    apply (le_div_iff₀ hr).mpr
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht' r)
    rw [Real.log_rpow ht'] at h
    linarith
  have hbase : β + Real.log t ≤ (C+1/r) * t^r := by
    calc _ ≤ C * t^r + t^r/r := add_le_add hsize hlog
         _ = _ := by ring
  have hpos : 1 ≤ β + Real.log t := by linarith [Real.log_nonneg ht]
  have H : t-1 < L * Real.sqrt t := by
    calc
      _ < p.eval (β+Real.log t) := hdraw
      _ ≤ A * (β+Real.log t)^d := polyBound p hd hpos
      _ ≤ A * ((C+1/r) * t^r)^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hbase d) hA
      _ = L * Real.sqrt t := by
        rw [mul_pow, ← Real.rpow_mul_natCast ht'.le, hrd, ← Real.sqrt_eq_rpow]
        dsimp [L]
        ring
  change t ≤ L^2+2
  nlinarith [sq_nonneg (L - Real.sqrt t), Real.sq_sqrt ht'.le]

end MissingLabel

open MissingLabel in
theorem OMA.solution : type_of% @OMA.S_mo_264063.main := by
  classical
  rintro ⟨p, hall⟩
  -- Choose the power law after fixing the proposed polynomial.
  let d := p.natDegree + 1
  let K := 8*d
  let η : ℝ := 1/(4*(d : ℝ))
  let r := 2*η
  have hd : 0 < d := Nat.succ_pos _
  have hK : 0 < K := by dsimp [K]; omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1 := by dsimp [η]; apply (div_le_one (by positivity)).mpr; linarith
  have hrel : η * (K : ℝ) = 2 := by dsimp [η,K]; push_cast; field_simp; ring
  have hrd : r * (d : ℝ) = 1/2 := by dsimp [r,η]; field_simp; ring
  have hr : 0 < r := by dsimp [r]; positivity
  let Z := ∑' i, weight η i
  have hs := summableWeight hη
  have hZ : 0 < Z := hs.tsum_pos (fun j => (weight_pos η j).le) 0 (weight_pos η 0)
  let μ (i : ℕ) := weight η i / Z
  have hμ (i : ℕ) : 0 < μ i := div_pos (weight_pos η i) hZ
  have hsum : HasSum μ 1 := by
    have H := hs.hasSum.div_const Z
    rwa [show (∑' i, weight η i) = Z from rfl, div_self hZ.ne'] at H
  have hmass (T : Finset ℕ) : ∑ j ∈ T, μ j ≤ 1 := hsum.tsum_eq ▸
    hsum.summable.sum_le_tsum T (fun j _ => (hμ j).le)
  let C := Z * (K : ℝ) ^ (1-η)
  let L := (1 + ∑ i ∈ p.support, |p.coeff i|) * (C + 1/r)^d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  -- The polynomial constraint bounds every possible witness label independently of β.
  let β := max 1 (C * (L^2+2)^r) + 1
  have hβ : 1 ≤ β := by dsimp [β]; linarith [le_max_left 1 (C*(L^2+2)^r)]
  obtain ⟨k,n,hn,hout⟩ := hall μ (fun j => (hμ j).le) hsum β
  have hkn : k ≤ n := by
    by_contra! h
    rw [tooFew μ k n (Finset.range k) (by simpa using h)] at hout
    exact (mul_pos (by linarith : 0 < β) (hμ k)).not_ge hout
  let B := Finset.Ico (k-k/K) k
  have hB (j : ℕ) (hj : j ∈ B) : (1-η) * μ j ≤ μ k := by
    dsimp [μ]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (weightComparison hη' hK hrel hj) hZ.le
  have hprob := hitBound (fun j => (hμ j).le) hmass k B (1-η) (by linarith)
    (by linarith) hB n (Finset.range k) (by simp)
  have hsize : β ≤ C * ((k : ℝ)+1)^r :=
    rateBound hK hZ hη' (hout.trans hprob)
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have ht : (k : ℝ)+1 ≤ L^2 + 2 :=
    cutoff (p := p) (d := d) (by dsimp [d]; omega) hr hC hrd (by linarith [Nat.cast_nonneg (α := ℝ) k])
      hβ hsize (by linarith)
  have := hsize.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ht hr.le) hC)
  dsimp only [β] at this
  linarith [le_max_right 1 (C*(L^2+2)^r)]
