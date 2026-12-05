import OMAStatements.S_mo_108700

open scoped BigOperators
open Matrix

open OMA.S_mo_108700

private theorem cell_minimal (m : ℕ) (s x : ℝ) (hs : 0<s) (hx : strictRoundingCell m s x)
    (j : ℤ) (hj : j ≠ (m:ℤ)) : |x-(m:ℝ)*s| < |x-(j:ℝ)*s| := by
  rcases hx with ⟨hl,hr⟩
  rcases lt_or_gt_of_ne hj with hj|hj
  · have H : (j:ℝ) ≤ (m:ℝ)-1 := by exact_mod_cast (show j ≤ (m:ℤ)-1 by omega)
    have E := mul_le_mul_of_nonneg_right H hs.le
    have H' : 0 ≤ x-(j:ℝ)*s := by linarith
    rw [abs_of_nonneg H',abs_lt]
    constructor <;> linarith
  · have H : (m:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show (m:ℤ)+1 ≤ j by omega)
    have E := mul_le_mul_of_nonneg_right H hs.le
    have H' : x-(j:ℝ)*s ≤ 0 := by linarith
    rw [abs_of_nonpos H',abs_lt]
    constructor <;> linarith

private theorem certified_example :
    strictRoundingCell 6369051672525773 (1/2^52) (Real.sqrt 2) ∧
    strictRoundingCell 6369051672525772 (1/2^53) (1/lowerRoot) ∧
    strictRoundingCell 9007199254740990 (1/2^54) (lowerRatio^2) ∧
    corner-roundedSquare = 1/2^54 ∧ Real.sqrt (corner-roundedSquare) = 1/2^27 ∧
    exampleMatrix.det = -(1/2^53) ∧
    energy exampleMatrix ![-1/2,1] < 0 ∧ 0 < energy exampleMatrix ![1,0] := by
  refine ⟨⟨?_,?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  · apply (Real.sqrt_lt' (by norm_num)).2
    norm_num
  · norm_num [strictRoundingCell,lowerRoot]
  · norm_num [strictRoundingCell,lowerRatio]
  · norm_num [corner,roundedSquare]
  · have E : corner-roundedSquare = (1/2^27:ℝ)^2 := by norm_num [corner,roundedSquare]
    rw [E,Real.sqrt_sq (by positivity)]
  · norm_num [exampleMatrix,Matrix.det_fin_two,corner]
  · norm_num [energy,exampleMatrix,Fin.sum_univ_two,corner]
  · norm_num [energy,exampleMatrix,Fin.sum_univ_two,corner]

private theorem factor_energy {n : ℕ} (L : Mat n) (x : Fin n → ℝ) :
    energy (factorGram L) x = ∑ k, (∑ i, x i * L i k)^2 := by
  calc
    _ = ∑ i, ∑ j, ∑ k, (x i*L i k)*(x j*L j k) := by
      unfold energy factorGram
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k, ∑ i, ∑ j, (x i*L i k)*(x j*L j k) := by
      have H (i : Fin n) : (∑ j, ∑ k, (x i*L i k)*(x j*L j k)) =
          ∑ k, ∑ j, (x i*L i k)*(x j*L j k) := Finset.sum_comm
      simp_rw [H]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem gram_positive {n : ℕ} (L : Mat n) (x : Fin n → ℝ) : 0 ≤ energy (factorGram L) x := by
  rw [factor_energy]
  positivity

private theorem cauchy_rows {n : ℕ} (L : Mat n) (x : Fin n → ℝ) :
    energy (absGram L) (fun i ↦ |x i|) ≤ (∑ i, (x i)^2)*(∑ i, factorGram L i i) := by
  have E := factor_energy (show Mat n from fun i j ↦ |L i j|) (fun i ↦ |x i|)
  change energy (absGram L) (fun i ↦ |x i|) = _ at E
  rw [E]
  calc
    _ ≤ ∑ k, (∑ i, (x i)^2)*(∑ i, (L i k)^2) := by
      apply Finset.sum_le_sum
      intro k _
      have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |x i|) (fun i ↦ |L i k|)
      simpa only [sq_abs] using H
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      unfold factorGram
      simp only [pow_two]
      exact Finset.sum_comm

private theorem gram_bound {n : ℕ} (A L : Mat n) (g : ℝ) (hg : 0≤g) (hg' : g<1)
    (hL : ∀ i, 0 < L i i) (hR : ∀ i j, |A i j-factorGram L i j| ≤ g*absGram L i j) :
    (∀ i, 0 < A i i) ∧
    (∀ x : Fin n → ℝ, -(g/(1-g))*(∑ i, A i i)*(∑ i, (x i)^2) ≤ energy A x) := by
  have E (i : Fin n) : absGram L i i = factorGram L i i := by
    simp [absGram,factorGram,← sq, sq_abs]
  have Hd (i : Fin n) : (1-g)*factorGram L i i ≤ A i i := by
    have h := (abs_le.mp (hR i i)).1
    rw [E] at h
    linarith
  have Gd (i : Fin n) : 0 < factorGram L i i := by
    have H : (L i i)^2 ≤ factorGram L i i := by
      have he := Finset.single_le_sum (f := fun k ↦ (L i k)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      simpa [factorGram,pow_two] using he
    exact (sq_pos_of_pos (hL i)).trans_le H
  refine ⟨fun i ↦ (mul_pos (sub_pos.mpr hg') (Gd i)).trans_le (Hd i),?_⟩
  intro x
  have hTrace : (∑ i, factorGram L i i) ≤ (∑ i, A i i)/(1-g) := by
    apply (le_div_iff₀ (sub_pos.mpr hg')).mpr
    rw [mul_comm,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ Hd i)
  have hE : -(g*energy (absGram L) (fun i ↦ |x i|)) ≤ energy (fun i j ↦ A i j-factorGram L i j) x := by
    unfold energy
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have H : |x i * (A i j-factorGram L i j) * x j| ≤
        g*(|x i| * absGram L i j * |x j|) := by
      rw [abs_mul,abs_mul]
      calc
        _ ≤ |x i| *(g*absGram L i j)*|x j| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR i j) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    exact (abs_le.mp H).1
  have hAdd : energy A x =
      energy (factorGram L) x + energy (fun i j ↦ A i j-factorGram L i j) x := by
    unfold energy
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = -(g*((∑ i, (x i)^2)*((∑ i, A i i)/(1-g)))) := by ring
    _ ≤ -(g*((∑ i, (x i)^2)*(∑ i, factorGram L i i))) := by
      exact neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTrace (by positivity)) hg)
    _ ≤ -(g*energy (absGram L) (fun i ↦ |x i|)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (cauchy_rows L x) hg)
    _ ≤ energy A x := by linarith [gram_positive L x]

private theorem matrix_bounds (n : ℕ) (A L : Mat n) (g : ℝ) (hg : 0≤g) (hg' : g<1)
    (hL : ∀ i, 0 < L i i) (hR : ∀ i j, |A i j-factorGram L i j| ≤ g*absGram L i j) :
    (∀ i, 0 < A i i) ∧
    (∀ x : Fin n → ℝ, -(g/(1-g))*(∑ i, A i i)*(∑ i, (x i)^2) ≤ energy A x) ∧
    (∀ x : Fin n → ℝ, -(g/(1-g))*(n:ℝ)*(∑ i, (x i)^2) ≤ energy (scaled A) x) := by
  obtain ⟨hA,hBound⟩ := gram_bound A L g hg hg' hL hR
  let d (i : Fin n) := Real.sqrt (A i i)
  let L' : Mat n := fun i j ↦ L i j / d i
  have hd (i : Fin n) : 0 < d i := Real.sqrt_pos.mpr (hA i)
  have hL' (i : Fin n) : 0 < L' i i := div_pos (hL i) (hd i)
  have hFactor (i j : Fin n) : factorGram L' i j = factorGram L i j/(d i*d j) := by
    unfold factorGram
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    exact div_mul_div_comm _ _ _ _
  have hAbs (i j : Fin n) : absGram L' i j = absGram L i j/(d i*d j) := by
    unfold absGram
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    change |L i k/d i| * |L j k/d j| = _
    rw [abs_div,abs_div,abs_of_pos (hd i),abs_of_pos (hd j),div_mul_div_comm]
  have hR' (i j : Fin n) : |scaled A i j-factorGram L' i j| ≤ g*absGram L' i j := by
    rw [hFactor,hAbs]
    change |A i j/(d i*d j)-factorGram L i j/(d i*d j)| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (mul_pos (hd i) (hd j)),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hR i j) (mul_nonneg (hd i).le (hd j).le)
  have hD (i : Fin n) : scaled A i i = 1 := by
    unfold scaled
    rw [Real.mul_self_sqrt (hA i).le,div_self (hA i).ne']
  refine ⟨hA,hBound,?_⟩
  intro x
  simpa only [hD,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
    (gram_bound (scaled A) L' g hg hg' hL' hR').2 x

private theorem beta_at_least_one (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    1 ≤ (1-u)⁻¹ := by
  rw [← one_div]
  exact (le_div_iff₀ (sub_pos.mpr hu')).mpr (by linarith)

private theorem local_range (u d : ℝ) (hu : 0≤u) (hu' : u<1) (hd : |d|≤u) :
    0 < 1+d ∧ 0 < (1+d)⁻¹ ∧ (1+d)⁻¹ ≤ (1-u)⁻¹ ∧
      |(1+d)⁻¹-1| ≤ (1-u)⁻¹-1 ∧ u ≤ (1-u)⁻¹-1 := by
  have H := (abs_le.mp hd).1
  have h0 : 0 < 1+d := by linarith
  have h1 : 0 < 1-u := sub_pos.mpr hu'
  have hb : (1+d)⁻¹ ≤ (1-u)⁻¹ := inv_anti₀ h1 (by linarith)
  have he : u/(1-u) = (1-u)⁻¹-1 := by
    field_simp [h1.ne']
    ring
  refine ⟨h0,inv_pos.mpr h0,hb,?_,?_⟩
  · rw [show (1+d)⁻¹-1 = -d/(1+d) by field_simp [h0.ne']; ring,
      abs_div,abs_neg,abs_of_pos h0,← he]
    exact (div_le_div_of_nonneg_right hd h0.le).trans (div_le_div_of_nonneg_left hu h1 (by linarith))
  · rw [← he]
    apply (le_div_iff₀ h1).mpr
    nlinarith [sq_nonneg u]

private theorem terminal_error (u : ℝ) (hu : 0≤u) (hu' : u<1) (x q : ℝ)
    (h : terminalRelative u x q) :
    |x-q| ≤ gamma u 2*|q| := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨h0,hp,hb,hR,_⟩ := local_range u d hu hu' hd
  let β := (1-u)⁻¹
  let ρ := (1+d)⁻¹
  have hβ : 1 ≤ β := beta_at_least_one u hu hu'
  change |ρ-1| ≤ β-1 at hR
  change ρ ≤ β at hb
  have hS : |ρ^2-1| ≤ β^2-1 := by
    have hp' : 0 < ρ := hp
    have H : 0 ≤ ρ+1 := by positivity
    rw [show ρ^2-1 = (ρ-1)*(ρ+1) by ring, abs_mul, abs_of_nonneg H]
    calc
      _ ≤ (β-1)*(β+1) := mul_le_mul hR (by linarith) (by positivity) (by linarith)
      _ = _ := by ring
  change |x-q| ≤ (β^2-1)*|q|
  rcases h with h|h
  · have E : x = ρ*q := by dsimp [ρ]; rw [h]; field_simp [h0.ne']
    rw [E,show ρ*q-q=(ρ-1)*q by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hR.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (by linarith : 0≤β)]))
      (abs_nonneg _)
  · have E : x = ρ^2*q := by dsimp [ρ]; rw [h]; field_simp [h0.ne']
    rw [E,show ρ^2*q-q=(ρ^2-1)*q by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hS (abs_nonneg _)

private theorem list_abs_sum (ps : List ℝ) : |ps.sum| ≤ (ps.map abs).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.sum_cons,List.map_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private theorem update_error (u : ℝ) (hu : 0≤u) (hu' : u<1) (ps : List ℝ)
    (a q : ℝ) (h : roundedUpdate u ps a q) :
    |a-(q+ps.sum)| ≤ gamma u (ps.length+2)*(|q|+(ps.map abs).sum) := by
  induction ps generalizing a with
  | nil =>
    simpa [roundedUpdate] using terminal_error u hu hu' a q h
  | cons p ps ih =>
    obtain ⟨t,y,⟨e,he,ht⟩,⟨d,hd,hy⟩,hrest⟩ := h
    obtain ⟨h0,hpos,hβ,hDiff,huB⟩ := local_range u d hu hu' hd
    let β := (1-u)⁻¹
    let ρ := (1+d)⁻¹
    let B := |q|+(ps.map abs).sum
    let W := q+ps.sum
    let G := gamma u (ps.length+2)
    have hβ1 : 1≤β := beta_at_least_one u hu hu'
    have hG : 0 ≤ G := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hβ1 (ps.length+2)
      simpa [G,gamma,β] using hh
    have hc : gamma u ((p::ps).length+2) = β*G+(β-1) := by
      change β^((p::ps).length+2)-1 = β*(β^(ps.length+2)-1)+(β-1)
      rw [show (p::ps).length+2=ps.length+2+1 by simp, pow_succ]
      ring
    have hME : a = ρ*y+t := by
      dsimp [ρ]
      rw [hy]
      field_simp [h0.ne']
      ring
    have heq : a-(q+(p::ps).sum) = ρ*(y-W)+(ρ-1)*W+e*p := by
      rw [hME,ht,List.sum_cons]
      dsimp [W]
      ring
    have hW : |W| ≤ B :=
      (abs_add_le _ _).trans (add_le_add le_rfl (list_abs_sum _))
    have hB : 0 ≤ B := le_trans (abs_nonneg W) hW
    have hR : |y-W| ≤ G*B := ih y hrest
    rw [heq,hc,List.map_cons,List.sum_cons]
    calc
      _ ≤ |ρ*(y-W)|+|(ρ-1)*W|+|e*p| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ β*(G*B)+(β-1)*B+(β-1)*|p| := by
        have hρ : 0 < ρ := hpos
        simp only [abs_mul,abs_of_pos hρ]
        exact add_le_add (add_le_add
          (mul_le_mul hβ hR (abs_nonneg _) (by linarith))
          (mul_le_mul hDiff hW (abs_nonneg _) (by linarith)))
          (mul_le_mul_of_nonneg_right (he.trans huB) (abs_nonneg _))
      _ ≤ _ := by
        have hExtra : 0 ≤ β*G*|p| := by positivity
        calc
          _ ≤ _ + β*G*|p| := le_add_of_nonneg_right hExtra
          _ = _ := by ring

private theorem split_sum {n : ℕ} (j : Fin n) (f : Fin n → ℝ)
    (h : ∀ k, j < k → f k = 0) :
    f j + (∑ k ∈ Finset.univ.filter (fun k ↦ k < j), f k) = ∑ k, f k := by
  rw [← Finset.sum_insert (by simp : j ∉ Finset.univ.filter (fun k : Fin n ↦ k < j))]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  apply h
  apply lt_of_not_ge
  intro H
  rcases lt_or_eq_of_le H with H|rfl
  · exact hk (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩))
  · exact hk (Finset.mem_insert_self _ _)

private theorem completed_bounds (n : ℕ) (u : ℝ) (A L : Mat n) (hu : 0 ≤ u) (hu' : u < 1)
    (hg' : gamma u (n+2) < 1) (h : completed u A L) :
    (∀ i j, |A i j-factorGram L i j| ≤ gamma u (n+2)*absGram L i j) ∧
    (∀ i, 0 < A i i) ∧
    (∀ x : Fin n → ℝ, -(gamma u (n+2)/(1-gamma u (n+2)))*(n:ℝ)*(∑ i, (x i)^2) ≤
      energy (scaled A) x) := by
  obtain ⟨hSym,hLow,hDiag,hSteps⟩ := h
  let g := gamma u (n+2)
  have hβ : 1 ≤ (1-u)⁻¹ := beta_at_least_one u hu hu'
  have hg : 0 ≤ g := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hβ (n+2)
    simpa [g,gamma] using H
  have Hlow (i j : Fin n) (hij : j ≤ i) : |A i j-factorGram L i j| ≤ g*absGram L i j := by
    obtain ⟨ps,hps,huA⟩ := hSteps i j hij
    let B := Finset.univ.filter (fun k : Fin n ↦ k < j)
    have hlen : ps.length ≤ n := by
      rw [hps.length_eq, precedingTerms, List.length_map, Finset.length_toList]
      exact (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
    have hP : L i j*L j j + ps.sum = factorGram L i j := by
      rw [hps.sum_eq, precedingTerms, Finset.sum_map_toList]
      exact split_sum j (fun k ↦ L i k * L j k) (fun k hk ↦ by rw [hLow j k hk,mul_zero])
    have hAbs : |L i j*L j j| + (ps.map abs).sum = absGram L i j := by
      rw [(hps.map abs).sum_eq, precedingTerms, List.map_map, Finset.sum_map_toList, abs_mul]
      simp only [Function.comp_apply,abs_mul]
      exact split_sum j (fun k ↦ |L i k| * |L j k|) (fun k hk ↦ by simp [hLow j k hk])
    have hStep := update_error u hu hu' ps (A i j) (L i j*L j j) huA
    rw [hP,hAbs] at hStep
    refine hStep.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact sub_le_sub_right (pow_le_pow_right₀ hβ (Nat.add_le_add_right hlen 2)) _
    · unfold absGram
      positivity
  have hResidual (i j : Fin n) : |A i j-factorGram L i j| ≤ g*absGram L i j := by
    rcases le_total j i with hij|hij
    · exact Hlow i j hij
    · have hA : A i j = A j i := (congrFun (congrFun hSym i) j).symm
      have hB : factorGram L i j = factorGram L j i := by
        unfold factorGram
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hC : absGram L i j = absGram L j i := by
        unfold absGram
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hA,hB,hC]
      exact Hlow j i hij
  obtain ⟨hA,_,hS⟩ := matrix_bounds n A L g hg hg' hDiag hResidual
  exact ⟨hResidual,hA,hS⟩

theorem OMA.solution : type_of% @OMA.S_mo_108700.main := by
  exact ⟨cell_minimal,certified_example,update_error,matrix_bounds,completed_bounds⟩
