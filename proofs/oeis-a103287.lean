import OMAStatements.S_oeis_a103287



namespace Hanna
open OMA.S_oeis_a103287

private def descending (n : ℕ) := (row n).reverse

noncomputable def x (n j : ℕ) : ℝ := ((descending n).getD j 0 : ℕ) / (3 : ℝ)^n

private theorem row_len (n : ℕ) : (row n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row, conv, ih]

private theorem desc_sorted (n : ℕ) : (descending n).Pairwise (· ≥ ·) := by
  apply List.pairwise_reverse.mpr
  cases n with
  | zero => simp [row]
  | succ n => exact List.pairwise_insertionSort _ _

private def mix : List ℕ → List ℕ
  | [] => []
  | a :: l => (2*a+l.headD 0) :: mix l

private theorem head_get (l : List ℕ) : l.headD 0 = l.getD 0 0 := List.headD_eq_getD

private theorem mix_at (l : List ℕ) (j : ℕ) :
    (mix l).getD j 0 = 2*l.getD j 0 + l.getD (j+1) 0 := by
  induction l generalizing j with
  | nil => simp [mix]
  | cons a l ih =>
    cases j with
    | zero => exact congrArg (2*a+·) (head_get l)
    | succ j => exact ih j

private theorem rev_conv_aux (l : List ℕ) (p : ℕ) :
    List.zipWith (·+·) (p :: l.map (2*·)) (l++[0]) = (p+l.headD 0) :: mix l := by
  induction l generalizing p with
  | nil => simp [mix]
  | cons a l ih => simp [mix, ih]

private theorem rev_conv (l : List ℕ) :
    (conv l).reverse = l.reverse.headD 0 :: mix l.reverse := by
  unfold conv
  rw [List.reverse_zipWith (by simp)]
  simpa [List.reverse_append, ← List.map_reverse] using rev_conv_aux l.reverse 0

private theorem anti_get {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    Antitone (fun j => l.getD j 0) := by
  intro i j hij
  change l.getD j 0 ≤ l.getD i 0
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
    exact hl.rel_get_of_le (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij
  · rw [List.getD_eq_default _ _ (by omega : l.length ≤ j)]
    exact Nat.zero_le _

private theorem mix_sorted {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (mix l).Pairwise (· ≥ ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj, mix_at, mix_at]
  have h := anti_get hl hij.le
  have h' := anti_get hl (Nat.succ_le_succ hij.le)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) h'

private theorem desc_step (n : ℕ) : descending (n+1) =
    (mix (descending n)).orderedInsert (· ≥ ·) ((descending n).headD 0) := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => Nat.le_antisymm h' h)
    (desc_sorted _) (List.Pairwise.orderedInsert _ _ (mix_sorted (desc_sorted n)))
  have hp := (List.reverse_perm ((conv (row n)).insertionSort (· ≤ ·))).trans
    ((List.perm_insertionSort _ _).trans (List.reverse_perm (conv (row n))).symm)
  rw [rev_conv] at hp
  exact hp.trans (List.perm_orderedInsert _ _ _).symm

private theorem mass_mix (l : List ℕ) : l.headD 0 + (mix l).sum = 3*l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mix, List.headD_cons, List.sum_cons]; omega

private theorem mass (n : ℕ) : (descending n).sum = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [desc_step, (List.perm_orderedInsert _ _ _).sum_eq, List.sum_cons, mass_mix, ih, pow_succ]
    omega

private theorem rank_mul {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (j : ℕ) :
    (j+1)*l.getD j 0 ≤ l.sum := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h := anti_get hl (Nat.zero_le (j+1))
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h
      have h' := ih (List.pairwise_cons.mp hl).2 j
      simp only [List.getD_cons_succ, List.sum_cons]
      rw [Nat.succ_mul]
      omega

theorem x_head (n : ℕ) : x n 0 = (a n : ℝ) / (3:ℝ)^n := by
  unfold x descending a
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [row_len]; omega), row_len]
  simp [List.getD_eq_getElem?_getD]

theorem x_nonneg (n j : ℕ) : 0 ≤ x n j := by unfold x; positivity

theorem x_rank (n j : ℕ) : x n j ≤ 1/((j:ℝ)+1) := by
  have h := rank_mul (desc_sorted n) j
  rw [mass] at h
  unfold x
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast h

private theorem inserted_rank {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (a j : ℕ) :
    (l.orderedInsert (· ≥ ·) a).getD j 0 ≤ max a (l.getD j 0) := by
  induction l generalizing j with
  | nil => cases j <;> simp [List.orderedInsert]
  | cons b l ih =>
    rw [List.orderedInsert_cons]
    split_ifs with h
    · cases j with
      | zero => simp
      | succ j =>
        have h' := anti_get hl (Nat.zero_le j)
        simp only [List.getD_cons_zero] at h'
        exact (h'.trans h).trans (le_max_left _ _)
    · cases j with
      | zero => simp
      | succ j => exact ih (List.pairwise_cons.mp hl).2 j

private theorem step_bound (n j : ℕ) :
    x (n+1) j ≤ max (x n 0 / 3) ((2*x n j + x n (j+1))/3) := by
  have h := inserted_rank (mix_sorted (desc_sorted n)) ((descending n).headD 0) j
  rw [← desc_step, mix_at, head_get] at h
  have hh : ((descending (n+1)).getD j 0 : ℝ) ≤
      max ((descending n).getD 0 0 : ℝ)
        (2*((descending n).getD j 0 : ℝ) + ((descending n).getD (j+1) 0 : ℝ)) := by
    exact_mod_cast h
  unfold x
  rw [pow_succ, max_div_div_right (by norm_num : (0:ℝ) ≤ 3)]
  rw [← div_div, div_le_div_iff_of_pos_right (by norm_num)]
  rw [← mul_div_assoc, ← add_div, max_div_div_right (by positivity)]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem head_decreasing (n : ℕ) : x (n+1) 0 ≤ x n 0 := by
  have hr := anti_get (desc_sorted n) (Nat.zero_le 1)
  have hx : x n 1 ≤ x n 0 := by
    unfold x
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity)
  have hz := x_nonneg n 0
  apply (step_bound n 0).trans
  apply max_le <;> linarith

theorem excess_step (n j : ℕ) (h : ℝ) (_hh : 0≤h) (hi : x n 0/3 ≤ h) :
    max (x (n+1) j-h) 0 ≤ (2*max (x n j-h) 0 + max (x n (j+1)-h) 0) / 3 := by
  have hs := step_bound n j
  have ha := le_max_left (x n j-h) 0
  have hb := le_max_left (x n (j+1)-h) 0
  have hc := le_max_right (x n j-h) 0
  have hd := le_max_right (x n (j+1)-h) 0
  rcases le_total (x n 0/3) ((2*x n j+x n (j+1))/3) with hw|hw
  · rw [max_eq_right hw] at hs
    apply max_le <;> linarith
  · rw [max_eq_left hw] at hs
    apply max_le <;> linarith

end Hanna

namespace Hanna

private noncomputable def major (s j : ℕ) : ℝ := 5 / (5*(j:ℝ)+5+s)

private lemma major_step (s j : ℕ) :
    (2 * major s j + major s (j+1))/3 ≤ major (s+1) j := by
  let z : ℝ := 5*j+5+s
  have hz : 5 ≤ z := by
    dsimp [z]
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
    linarith
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < z+1 := by linarith
  have hz5 : 0 < z+5 := by linarith
  change (2*(5/z) + 5/(5*((j+1:ℕ):ℝ)+5+s))/3 ≤ 5/(5*(j:ℝ)+5+((s+1:ℕ):ℝ))
  rw [show 5*((j+1:ℕ):ℝ)+5+s=z+5 by push_cast; dsimp [z]; ring,
      show 5*(j:ℝ)+5+((s+1:ℕ):ℝ)=z+1 by push_cast; dsimp [z]; ring]
  field_simp
  nlinarith

theorem smoothing (u : ℕ → ℕ → ℝ)
    (h₀ : ∀ j : ℕ, u 0 j ≤ 1/((j:ℝ)+1))
    (hs : ∀ s j, u (s+1) j ≤ (2*u s j + u s (j+1))/3)
    (s : ℕ) : u s 0 ≤ 5/((s:ℝ)+5) := by
  have bound (s j : ℕ) : u s j ≤ major s j := by
    induction s generalizing j with
    | zero =>
      refine (h₀ j).trans ?_
      unfold major
      have h : (0:ℝ)<(j:ℝ)+1 := by positivity
      push_cast
      field_simp
      linarith
    | succ s ih =>
      apply (hs s j).trans
      refine le_trans ?_ (major_step s j)
      linarith [ih j, ih (j+1)]
  simpa [major,add_comm] using bound s 0

noncomputable def iter : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, v, j => v j
  | s+1, v, j => (2*iter s v j + iter s v (j+1))/3

theorem smooth (v : ℕ → ℝ) (hv : ∀ j : ℕ, v j ≤ 1/((j:ℝ)+1)) (s : ℕ) :
    iter s v 0 ≤ 5/((s:ℝ)+1) := by
  have h := smoothing (fun i j => iter i v j) hv (fun _ _ => le_rfl) s
  refine h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

end Hanna

namespace Hanna
open Filter Asymptotics
open OMA.S_oeis_a103287

theorem excess_interval (x : ℕ → ℕ → ℝ)
    (nonneg : ∀ n j, 0 ≤ x n j) (rank : ∀ n j, x n j ≤ 1/((j:ℝ)+1))
    (dec : ∀ n, x (n+1) 0 ≤ x n 0)
    (step : ∀ n j h, 0 ≤ h → x n 0/3 ≤ h →
      max (x (n+1) j-h) 0 ≤ (2*max (x n j-h) 0 + max (x n (j+1)-h) 0)/3)
    (K : ℕ → (ℕ → ℝ) → ℕ → ℝ) (K0 : ∀ v j, K 0 v j = v j)
    (Ks : ∀ s v j, K (s+1) v j = (2*K s v j+K s v (j+1))/3)
    (smooth : ∀ (v : ℕ → ℝ), (∀ j, v j ≤ 1/((j:ℝ)+1)) →
      ∀ s : ℕ, K s v 0 ≤ 5/((s:ℝ)+1)) (t s : ℕ) :
    x (t+s) 0 ≤ x t 0/3 + 5/((s:ℝ)+1) := by
  let h := x t 0/3
  have hh : 0 ≤ h := div_nonneg (nonneg _ _) (by norm_num)
  have mon : Antitone (fun i => x i 0) := antitone_nat_of_succ_le dec
  have B (r j : ℕ) : max (x (t+r) j-h) 0 ≤ K r (x t) j := by
    induction r generalizing j with
    | zero => simp only [Nat.add_zero,K0]; exact max_le (by linarith) (nonneg _ _)
    | succ r ih =>
      rw [Ks]
      have ht : x (t+r) 0 / 3 ≤ h := by
        dsimp [h]
        gcongr
        exact mon (Nat.le_add_right _ _)
      exact (step (t+r) j h hh ht).trans (by gcongr <;> apply ih)
  have H := (le_max_left (x (t+s) 0-h) 0).trans ((B s 0).trans (smooth _ (rank t) s))
  dsimp [h] at H
  linarith

theorem inverse_width_bound (b : ℕ → ℝ) (h0 : b 0 ≤ 1) (pos : ∀ n, 0 ≤ b n)
    (interval : ∀ t s : ℕ, b (t+s) ≤ b t/3+5/((s:ℝ)+1))
    (n : ℕ) : b n * ((n:ℝ)+1) ≤ 30 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n; simpa using (show b 0 ≤ 30 by linarith)
    let t := n/2
    let s := n-t
    have ht : t < n := by dsimp [t]; omega
    have hn : t+s=n := by dsimp [s]; omega
    have h₁ : (n:ℝ)+1 ≤ 2*((t:ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 2*(t+1) by dsimp [t]; omega)
    have h₂ : (n:ℝ)+1 ≤ 2*((s:ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 2*(s+1) by dsimp [t,s]; omega)
    have ih' := ih t ht
    have e := interval t s
    rw [hn] at e
    calc b n*((n:ℝ)+1) ≤ (b t/3+5/((s:ℝ)+1))*((n:ℝ)+1) := by gcongr
         _ = b t/3*((n:ℝ)+1)+5/((s:ℝ)+1)*((n:ℝ)+1) := by ring
         _ ≤ b t/3*(2*((t:ℝ)+1))+5/((s:ℝ)+1)*(2*((s:ℝ)+1)) := by
           apply add_le_add
           · exact mul_le_mul_of_nonneg_left h₁ (div_nonneg (pos _) (by norm_num))
           · exact mul_le_mul_of_nonneg_left h₂ (by positivity)
         _ ≤ 30 := by
           have e' : 5/((s:ℝ)+1)*(2*((s:ℝ)+1)) = 10 := by
             field_simp
             ring
           rw [e']
           nlinarith

theorem not_asymptotic_of_bound
    (H : ∀ n : ℕ, ((a n : ℝ)/(3:ℝ)^n)*((n:ℝ)+1) ≤ 30) :
    ¬ (type_of% @OMA.S_oeis_a103287.main) := by
  intro h
  have hl : Tendsto (fun n : ℕ => Real.logb 3 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<3)).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ n : ℕ in atTop, 1080 < Real.logb 3 (n:ℝ) := hl.eventually_gt_atTop _
  have hz : ∀ᶠ n : ℕ in atTop, (3:ℝ)^n * Real.logb 3 (n:ℝ)/(18*(n:ℝ)) ≠ 0 := by
    filter_upwards [hbig,eventually_gt_atTop (0:ℕ)] with n hb hn
    have : 0 < Real.logb 3 (n:ℝ) := by linarith
    positivity
  have hlim := (isEquivalent_iff_tendsto_one hz).mp h
  have hhalf := hlim.eventually_const_lt (by norm_num : (1:ℝ)/2<1)
  obtain ⟨n,half,big,hn⟩ := (hhalf.and (hbig.and (eventually_gt_atTop (0:ℕ)))).exists
  change (1:ℝ)/2 < (a n:ℝ)/((3:ℝ)^n*Real.logb 3 (n:ℝ)/(18*(n:ℝ))) at half
  have logpos : 0 < Real.logb 3 (n:ℝ) := by linarith
  have nt : 0 < (n:ℝ) := by exact_mod_cast hn
  have pw : 0 < (3:ℝ)^n := by positivity
  have hb := H n
  have hbn : ((a n:ℝ)/(3:ℝ)^n) * n ≤ 30 := le_trans (by gcongr; linarith) hb
  have e : (3:ℝ)^n * Real.logb 3 (n:ℝ) < (a n:ℝ)*(36*n) := by
    rw [lt_div_iff₀ (by positivity)] at half
    field_simp at half
    nlinarith
  have e' : (a n:ℝ)*n ≤ 30*(3:ℝ)^n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pw] at hbn
    exact hbn
  nlinarith [mul_pos pw (sub_pos.mpr big)]
end Hanna

namespace Hanna
open OMA.S_oeis_a103287


theorem largest_bound (n : ℕ) : ((a n : ℝ)/(3:ℝ)^n)*((n:ℝ)+1) ≤ 30 := by
  rw [← x_head]
  apply inverse_width_bound (fun t => x t 0)
  · simpa using x_rank 0 0
  · exact fun t => x_nonneg t 0
  · exact excess_interval x x_nonneg x_rank head_decreasing excess_step iter
      (fun _ _=>rfl) (fun _ _ _=>rfl) smooth
end Hanna

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103287.main) :=
  Hanna.not_asymptotic_of_bound Hanna.largest_bound
