import OMAStatements.S_mo_482810
section
open OMA.S_mo_482810
namespace EllipsoidPacking
noncomputable section
def rounded (k : ℕ) (x : ℝ) : ℤ :=
  if x < 0 then -⌊|x| * ((k:ℝ)+1)⌋ else ⌊|x| * ((k:ℝ)+1)⌋
lemma coords {d : ℕ} {x : Fin d → ℝ} (hx : lengthsq x ≤ 1) (i : Fin d) : |x i| ≤ 1 := by
  have h := Finset.single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  change ∑ j, (x j)^2 ≤ 1 at hx
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i+1),sq_nonneg (x i-1),sq_abs (x i)]
lemma round_bounds (k : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |rounded k x| ≤ (k+1:ℕ) ∧ |(rounded k x:ℝ)/((k:ℝ)+1)| ≤ |x| ∧
      |x-(rounded k x:ℝ)/((k:ℝ)+1)| ≤ 1/((k:ℝ)+1) := by
  let s : ℝ := k+1
  have hs : 0 < s := by dsimp [s]; positivity
  let t := ⌊|x| * s⌋
  have ht : 0 ≤ t := Int.floor_nonneg.mpr (mul_nonneg (abs_nonneg _) hs.le)
  have hl : (t:ℝ) ≤ |x| * s := Int.floor_le _
  have hu : |x| * s < (t:ℝ)+1 := Int.lt_floor_add_one _
  have htK : t ≤ ((k+1:ℕ):ℤ) := by
    have H := hl.trans (mul_le_of_le_one_left hs.le hx)
    change (t:ℝ) ≤ k+1 at H; exact_mod_cast H
  have ht0 : (0:ℝ) ≤ t := by exact_mod_cast ht
  have h1 := (div_le_iff₀ hs).mpr hl
  have h2 : |x|-(t:ℝ)/s ≤ 1/s := by field_simp [hs.ne']; linarith
  by_cases h : x < 0
  · change |(if x<0 then -t else t)| ≤ _ ∧ _; simp only [rounded,if_pos h,Int.cast_neg]
    change |-t| ≤ _ ∧ |-(t:ℝ)/s| ≤ |x| ∧ |x- -(t:ℝ)/s| ≤ 1/s
    rw [abs_neg,abs_of_nonneg ht,neg_div,abs_neg,abs_of_nonneg (div_nonneg ht0 hs.le)]
    refine ⟨htK,h1,?_⟩; rw [abs_of_neg h] at h1 h2; rw [abs_le]; constructor <;> linarith [one_div_pos.mpr hs]
  · simp only [rounded,if_neg h]
    change |t| ≤ _ ∧ |(t:ℝ)/s| ≤ |x| ∧ |x-(t:ℝ)/s| ≤ 1/s
    rw [abs_of_nonneg ht,abs_of_nonneg (div_nonneg ht0 hs.le),abs_of_nonneg (by simpa [abs_of_nonneg (le_of_not_gt h)] using sub_nonneg.mpr h1 : 0 ≤ x-(t:ℝ)/s)]
    exact ⟨htK,h1,by simpa [abs_of_nonneg (le_of_not_gt h)] using h2⟩
end
end EllipsoidPacking
end
section
open OMA.S_mo_482810 Filter Set
open scoped Topology
namespace EllipsoidPacking
noncomputable section
lemma err {x y u v e : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hxu : |x-u| ≤ e) (hyv : |y-v| ≤ e) : (x-y)^2 ≤ (u-v)^2 + 8*e := by
  have h1 : |(x-u)-(y-v)| ≤ e+e := (abs_sub _ _).trans (add_le_add hxu hyv)
  have h2 : |(x-y)+(u-v)| ≤ 4 := by
    calc
      _ ≤ (|x|+|y|)+(|u|+|v|) := (abs_add_le ..).trans (add_le_add (abs_sub ..) (abs_sub ..))
      _ ≤ _ := by linarith
  have h := mul_le_mul h1 h2 (abs_nonneg _) (by linarith [abs_nonneg (x-u)])
  rw [←abs_mul] at h
  nlinarith [le_abs_self (((x-u)-(y-v))*((x-y)+(u-v)))]

lemma to_grid {d m} (a : Fin d → ℝ) (h : feasible a m) (k : ℕ) : grid a m k := by
  obtain ⟨x,hn,hd⟩ := h
  let z (j : Fin m) (i : Fin d) := rounded k (x j i)
  have H (j i) := round_bounds k (x j i) (coords (hn j) i)
  refine ⟨z,fun j i => (H j i).1, fun j => le_trans ?_ (hn j),fun j l hjl => (hd j l hjl).trans ?_⟩
  · apply Finset.sum_le_sum; intro i _; exact sq_le_sq.mpr (H j i).2.1
  · unfold dsq lengthsq
    have Hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
      (err (coords (hn j) i) (coords (hn l) i)
       ((H j i).2.1.trans (coords (hn j) i)) ((H l i).2.1.trans (coords (hn l) i))
       (H j i).2.2 (H l i).2.2) (sq_nonneg (a i)))
    simpa only [mul_add, Finset.sum_add_distrib, ←Finset.sum_mul, decode,z,div_eq_mul_inv,one_mul,
      mul_assoc,mul_comm,mul_left_comm] using Hs

lemma from_grid {d m} (a : Fin d → ℝ) (h : ∀ k, grid a m k) : feasible a m := by
  choose z hz hn hd using h
  let v (k : ℕ) (j : Fin m) (i : Fin d) := decode k (z k j) i
  let box : Set (Fin m → Fin d → ℝ) := pi univ fun _ => pi univ fun _ => Icc (-1) 1
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hb (k : ℕ) : v k ∈ box := fun j _ i _ => abs_le.mp (coords (hn k j) i)
  obtain ⟨x,_,φ,hφ,hx⟩ := hc.tendsto_subseq hb
  have ht (j i) : Tendsto (fun k => v (φ k) j i) atTop (𝓝 (x j i)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx j) i
  have h0 : Tendsto (fun k => 8*lengthsq a / ((φ k:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hφ.tendsto_atTop).const_mul (8*lengthsq a)
  refine ⟨x,fun j => ?_,fun j l hne => ?_⟩
  · exact le_of_tendsto_of_tendsto (tendsto_finsetSum _ (fun i _ => (ht j i).pow 2))
       tendsto_const_nhds (Eventually.of_forall fun k => hn (φ k) j)
  · have hc' := (tendsto_finsetSum Finset.univ (fun i _ => (((ht j i).sub (ht l i)).pow 2).const_mul ((a i)^2))).add h0
    rw [add_zero] at hc'
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hc' (Eventually.of_forall fun k => hd (φ k) j l hne)
end
end EllipsoidPacking
end
section
open OMA.S_mo_482810 Finset
namespace EllipsoidPacking
noncomputable section
lemma one_coord {m : ℕ} (x : Fin m → ℝ) :
    ∑ j, ∑ l, (x j-x l)^2 =
    2*(m:ℝ)*∑ j, (x j)^2 - 2*(∑ j, x j)^2 := by
  simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin, nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul]
  ring
lemma radius_bound {d m} {a : Fin d → ℝ} {R : ℝ} (hR : ∀ i, |a i| ≤ R)
    (hf : feasible a m) : (m:ℝ)*(2-R^2) ≤ 2 := by
  by_cases hm : m=0
  · simp [hm]
  obtain ⟨x,hn,hd⟩ := hf
  have hpos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hdiag (j : Fin m) : ∑ l : Fin m, (if j=l then (0:ℝ) else 4) = 4*((m:ℝ)-1) := by
    have ht (l : Fin m) : (if j=l then (0:ℝ) else 4) = 4-(if j=l then 4 else 0) := by split_ifs <;> norm_num
    simp_rw [ht]; rw [sum_sub_distrib]; simp; ring
  have hL : 4*(m:ℝ)*((m:ℝ)-1) ≤ ∑ j, ∑ l, dsq a (x j) (x l) := by
    calc
      _ = ∑ j : Fin m, ∑ l : Fin m, (if j=l then (0:ℝ) else 4) := by simp_rw [hdiag]; simp; ring
      _ ≤ _ := by
        apply sum_le_sum; intro j _; apply sum_le_sum; intro l _; split_ifs with h
        · subst l; simp [dsq]
        · exact hd j l h
  have hT (i : Fin d) : ∑ j, ∑ l, (a i)^2*(x j i-x l i)^2 ≤
      ∑ j, 2*(m:ℝ)*(a i)^2*(x j i)^2 := by
    simp only [←Finset.mul_sum,one_coord]
    nlinarith [mul_nonneg (sq_nonneg (a i)) (sq_nonneg (∑ j, x j i))]
  have hsum (j : Fin m) : (∑ i, (a i)^2*(x j i)^2) ≤ R^2 := by
    calc
      _ ≤ ∑ i, R^2*(x j i)^2 := by
        apply sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hR i).trans (le_abs_self R))) (sq_nonneg _)
      _ ≤ _ := by rw [←Finset.mul_sum]; simpa [lengthsq] using mul_le_mul_of_nonneg_left (hn j) (sq_nonneg R)
  have hbound : ∑ j, ∑ l, dsq a (x j) (x l) ≤ 2*(m:ℝ)^2*R^2 := by
    unfold dsq
    calc
      _ = ∑ i, ∑ j, ∑ l, (a i)^2*(x j i-x l i)^2 := by
        calc
          _ = ∑ j, ∑ i, ∑ l, (a i)^2*(x j i-x l i)^2 :=
            sum_congr rfl fun j _ => sum_comm
          _ = _ := sum_comm
      _ ≤ ∑ i, ∑ j, 2*(m:ℝ)*(a i)^2*(x j i)^2 := sum_le_sum fun i _ => hT i
      _ = ∑ j, 2*(m:ℝ)*(∑ i, (a i)^2*(x j i)^2) := by rw [Finset.sum_comm]; simp only [mul_assoc,Finset.mul_sum]
      _ ≤ ∑ _j : Fin m, 2*(m:ℝ)*R^2 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsum j) (by positivity)
      _ = _ := by simp; ring
  have h := hL.trans hbound
  by_contra! hh; nlinarith [mul_pos hpos (sub_pos.mpr hh)]
end
end EllipsoidPacking
end
section
namespace EllipsoidPacking
noncomputable section
end
end EllipsoidPacking

end

open EllipsoidPacking OMA.S_mo_482810 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_482810.main := fun _ a _ =>
  ⟨⟨to_grid a,from_grid a⟩,fun _ => radius_bound⟩
