import OMAStatements.S_oeis_a165885

/-!
STATUS: NEW

David Bevan conjectured the sharp asymptotic for the minimum total denomination
of a two-coin basis (OEIS A165885, https://oeis.org/A165885). His radix construction
gives the upper bound. For the matching lower bound, split the coins by size and
charge each amount above twice the cutoff to its large summands.
The registered statement is due to Sudharsan Rajendiran.
-/

namespace Bevan
open OMA.S_oeis_a165885

private lemma weight_card (s : Finset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    s.card*(s.card+1) ≤ 2*∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hl ih =>
    have ha : a ∉ s := fun ha => (hl a ha).false
    have hp' (i) (hi : i∈s) : 0 < i := hp i (Finset.mem_insert_of_mem hi)
    have hc := Finset.card_le_card (show s ⊆ Finset.Icc 1 (a-1) by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨hp' i hi,by have := hl i hi; omega⟩)
    rw [Nat.card_Icc] at hc
    have hpa := hp a (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    have hi := ih hp'
    have hca : s.card+1 ≤ a := by omega
    nlinarith only [hi, hca]

private lemma image_weight {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ y ∈ s.image f, y) ≤ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.image_insert, Finset.sum_insert hx]
    by_cases h : f x ∈ s.image f
    · rw [Finset.insert_eq_of_mem h]; omega
    · rw [Finset.sum_insert h]; omega

private lemma union_weight (s t : Finset ℕ) :
    (∑ x ∈ s ∪ t, x) ≤ (∑ x ∈ s, x) + ∑ x ∈ t, x := by
  have e := Finset.sum_union_inter (s₁:=s) (s₂:=t) (f:=id)
  simp only [id_eq] at e
  omega

private lemma coverage (n h : ℕ) (S : Finset ℕ)
    (cov : ∀ m ∈ Finset.Icc 1 n, m∈S ∨ ∃ x∈S, ∃ y∈S, x+y=m) :
    let L := S.filter (· ≤ h)
    let B := S.filter (fun x => ¬x ≤ h)
    (n-2*h)*(n-2*h+1) ≤ 2*(L.card+1+2*B.card)*(∑ x ∈ B, x) := by
  let L := S.filter (· ≤ h)
  let B := S.filter (fun x => ¬x ≤ h)
  let F := fun z : ℕ × ℕ => z.1+z.2-2*h
  let M := (insert 0 L) ×ˢ B
  let D := B ×ˢ B
  change _ ≤ 2 * (L.card+1+2*B.card)*_
  have cover : Finset.Icc 1 (n-2*h) ⊆ M.image F ∪ D.image F := by
    intro t ht
    obtain ⟨h1,ht'⟩ := Finset.mem_Icc.mp ht
    have hm : t+2*h ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by omega)
    rcases cov _ hm with hj | ⟨x,hx,y,hy,hxy⟩
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨(0,t+2*h),Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_filter.mpr ⟨hj,by omega⟩⟩,?_⟩
      dsimp [F]; omega
    · by_cases hxs : x ≤ h
      · have hys : ¬y≤h := by omega
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,hxs⟩), Finset.mem_filter.mpr ⟨hy,hys⟩⟩,by dsimp [F]; omega⟩)
      · by_cases hys : y ≤ h
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy,hys⟩),Finset.mem_filter.mpr ⟨hx,hxs⟩⟩,by dsimp [F]; omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hx,hxs⟩,Finset.mem_filter.mpr ⟨hy,hys⟩⟩,by dsimp [F]; omega⟩)
  have mixed : (∑ z ∈ M, F z) ≤ (L.card+1)*(∑ x ∈ B, x) := by
    calc
      _ ≤ ∑ z ∈ M, z.2 := Finset.sum_le_sum fun z hz => by
        have hs := (Finset.mem_product.mp (show z ∈ (insert 0 L) ×ˢ B from hz)).1
        have hx : z.1 ≤ h := (Finset.mem_insert.mp hs).elim (fun e => by omega) (fun hL => (Finset.mem_filter.mp hL).2)
        dsimp [F]; omega
      _ = (insert 0 L).card * (∑ x ∈ B, x) := by simp [M,Finset.sum_product]
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_insert_le _ _)
  have large : (∑ z ∈ D, F z) ≤ (2*B.card)*(∑ x ∈ B, x) := by
    calc
      _ ≤ ∑ z ∈ D, (z.1+z.2) := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = _ := by
        simp only [D,Finset.sum_product,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        rw [← Finset.mul_sum]
        simp only [Nat.cast_id]
        ring
  have ta := weight_card (Finset.Icc 1 (n-2*h)) (fun x hx => (Finset.mem_Icc.mp hx).1)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at ta
  have wm := Finset.sum_le_sum_of_subset (f:=id) cover
  have uu := union_weight (M.image F) (D.image F)
  have im := image_weight M F
  have id' := image_weight D F
  simp only [id_eq] at wm
  calc
    _ ≤ 2*((L.card+1)*(∑ x∈B,x)+(2*B.card)*(∑ x∈B,x)) := by omega
    _ = 2*(L.card+1+2*B.card)*(∑ x∈B,x) := by ring

theorem finite_lower (n h : ℕ) : ∃ r b W : ℕ,
    r*(r+1)+2*W ≤ 2*a n ∧ h*b ≤ a n ∧ (n-2*h)*(n-2*h+1) ≤ 2*(r+1+2*b)*W := by
  let C := {s : ℕ | ∃ S : Finset ℕ, (∀ x ∈ S, 0 < x) ∧
     (∀ m ∈ Finset.Icc 1 n, m∈S ∨ ∃ x∈S, ∃ y∈S, x+y=m) ∧ S.sum id=s}
  have ne : C.Nonempty := ⟨_,Finset.Icc 1 n,fun _ hx => (Finset.mem_Icc.mp hx).1,fun _ hx => Or.inl hx,rfl⟩
  obtain ⟨S,hp,hcov,hA⟩ := (show a n ∈ C from Nat.sInf_mem ne)
  let L := S.filter (· ≤ h)
  let B := S.filter (fun x => ¬x ≤ h)
  have hsum : (∑ i∈L,i)+(∑ i∈B,i)=a n := (Finset.sum_filter_add_sum_filter_not S (·≤h) id).trans hA
  have htri := weight_card L (fun i hi => hp i (Finset.mem_filter.mp hi).1)
  have hc : h*B.card ≤ ∑ i∈B,i := by
    calc
      _ = ∑ _ ∈ B, h := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun _ hmem => by have := (Finset.mem_filter.mp hmem).2; omega
  exact ⟨L.card,B.card,(∑ x∈B,x),by omega,by omega,coverage n h S hcov⟩
end Bevan

namespace Bevan
open OMA.S_oeis_a165885 Finset Filter

/-- Bevan's radix sets cover every integer up to the radix times the number of blocks. -/
theorem radix_upper (n r s : ℕ) (hr : 0 < r) (hn : n  ≤  r*s) :
    2*a n  ≤  (r+1)*r + r*((s+1)*s) := by
  let L := Finset.range (r+1)
  let H := (Finset.range (s+1)).image (r*·)
  let S := (L ∪ H).erase 0
  have hpos : ∀ x ∈ S, 0<x := fun x hx => Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have small (x : ℕ) (hp : 0<x) (hx : x  ≤  r) : x ∈ S :=
    Finset.mem_erase.mpr ⟨hp.ne', Finset.mem_union_left H (Finset.mem_range.mpr (by omega))⟩
  have big (j : ℕ) (hp : 0<j) (hj : j  ≤  s) : r*j ∈ S :=
    Finset.mem_erase.mpr ⟨(Nat.mul_pos hr hp).ne', Finset.mem_union_right L
      (Finset.mem_image_of_mem (r*·) (Finset.mem_range.mpr (by omega)))⟩
  have hs : a n  ≤  S.sum id := by
    apply Nat.sInf_le
    refine ⟨S, hpos, ?_, rfl⟩
    intro m hm
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
    have he := Nat.mod_add_div m r
    have hq := Nat.div_le_of_le_mul (h2.trans hn)
    have hd := Nat.mod_lt m hr
    by_cases h : m/r = 0
    · rw [h, Nat.mul_zero, Nat.add_zero] at he
      exact Or.inl (small m h1 (by omega))
    have hbig := big (m/r) (Nat.pos_of_ne_zero h) hq
    by_cases h0 : m%r = 0
    · rw [h0,Nat.zero_add] at he; exact Or.inl (he ▸ hbig)
    exact Or.inr ⟨m%r,small _ (by omega) hd.le,r*(m/r),hbig,he⟩
  have he := Finset.sum_le_sum_of_subset (f:=id) (Finset.erase_subset 0 (L ∪ H))
  have hU := Finset.sum_union_inter (s₁:=L) (s₂:=H) (f:=id)
  have hL : (∑ i ∈ L, id i)*2 = (r+1)*r := by
    simpa [L] using Finset.sum_range_id_mul_two (r+1)
  have hH : (∑ i ∈ H, id i)*2 = r*((s+1)*s) := by
    have hi : Set.InjOn (r*·) (↑(Finset.range (s+1)) : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h
    unfold H
    rw [Finset.sum_image hi]
    change (∑ i ∈ Finset.range (s+1), r*i)*2 = _
    rw [← Finset.mul_sum, Nat.mul_assoc, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  change S.sum id  ≤  _ at he
  omega

private theorem radix_cube (n m : ℕ) (hm : 1 ≤ m) (hn : n ≤ 4*(m+1)^3) :
    a n  ≤  6*m^4+110*m^3 := by
  have h := radix_upper n (2*(m+1)^2) (2*(m+1)) (by positivity) (by nlinarith)
  have h1 : m  ≤  m^3 := by nlinarith [Nat.pow_le_pow_left hm 2, Nat.mul_le_mul_left m (Nat.pow_le_pow_left hm 2)]
  have h2 : m^2  ≤  m^3 := by nlinarith [Nat.mul_le_mul_left (m^2) hm]
  have h0 : 1  ≤  m^3 := by omega
  nlinarith

private theorem upper_scale (m : ℕ) :
    (3/4*(2:ℝ)^((1:ℝ)/3)) * (4*(m:ℝ)^3)^((4:ℝ)/3) = 6*(m:ℝ)^4 := by
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul (by positivity : (0:ℝ)  ≤  m), show ((3:ℕ):ℝ)*(4/3)=4 by norm_num,
    Real.rpow_ofNat]
  have h4 : (4:ℝ)^((4:ℝ)/3) = (2:ℝ)^((8:ℝ)/3) := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  rw [h4]
  have h2 : (2:ℝ)^((1:ℝ)/3)*(2:ℝ)^((8:ℝ)/3) = 8 := by
    rw [← Real.rpow_add (by norm_num), show (1:ℝ)/3+8/3=3 by norm_num]
    norm_num
  linear_combination (3/4*(m:ℝ)^4)*h2

theorem upper_ratio (ε : ℝ) (hε : 0<ε) : ∀ᶠ n : ℕ in Filter.atTop,
    (a n : ℝ)/(n:ℝ)^((4:ℝ)/3)  ≤  3/4*(2:ℝ)^((1:ℝ)/3)+ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (110/ε + 1)
  have hMpos : 1 ≤ M := by
    have h := div_pos (by norm_num : (0:ℝ)<110) hε
    exact_mod_cast (show (1:ℝ) ≤ M by linarith)
  filter_upwards [Filter.eventually_ge_atTop (4*M^3)] with n hn
  let m := Nat.findGreatest (fun i => 4*i^3 ≤ n) n
  have hMn : M ≤ n := by nlinarith [Nat.mul_le_mul_left M (Nat.pow_le_pow_left hMpos 2)]
  have hMm : M ≤ m := Nat.le_findGreatest hMn hn
  have hm : 1 ≤ m := hMpos.trans hMm
  have hLo : 4*m^3 ≤ n := Nat.findGreatest_spec (P:=fun i => 4*i^3 ≤ n) hMn hn
  have hmn : m<n := by nlinarith [Nat.mul_le_mul_left m (Nat.pow_le_pow_left hm 2)]
  have hHi : n < 4*(m+1)^3 := by
    by_contra! h
    have hh : m+1 ≤ m := Nat.le_findGreatest (by omega : m+1 ≤ n) h
    omega
  have h := radix_cube n m hm hHi.le
  have hnpos : 0<n := by omega
  let v := (n:ℝ)^((4:ℝ)/3)
  let c := 3/4*(2:ℝ)^((1:ℝ)/3)
  have hv : 0<v := Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsc : (4*(m:ℝ)^3)^((4:ℝ)/3)  ≤  v :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hLo) (by norm_num)
  have hm4 : (m:ℝ)^4  ≤  v := by
    have hh : (m:ℝ)^3  ≤  4*(m:ℝ)^3 := by nlinarith [show (0:ℝ) ≤ (m:ℝ)^3 by positivity]
    have hz := Real.rpow_le_rpow (by positivity : 0 ≤ (m:ℝ)^3) hh (by norm_num : (0:ℝ) ≤ 4/3)
    rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ)  ≤  m),
      show ((3:ℕ):ℝ)*(4/3)=4 by norm_num, Real.rpow_ofNat] at hz
    exact hz.trans hsc
  have hmain : 6*(m:ℝ)^4  ≤  c*v := by
    rw [← upper_scale]; exact mul_le_mul_of_nonneg_left hsc hc
  have hdel : 110  ≤  ε*(m:ℝ) := by
    have hh : 110/ε  ≤  (m:ℝ) := by
      have hmreal : (M:ℝ) ≤ m := by exact_mod_cast hMm
      linarith
    exact (div_le_iff₀' hε).mp hh
  have he : 110*(m:ℝ)^3  ≤  ε*v := calc
    110*(m:ℝ)^3  ≤  (ε*(m:ℝ))*(m:ℝ)^3 := mul_le_mul_of_nonneg_right hdel (by positivity)
    _ = ε*(m:ℝ)^4 := by ring
    _  ≤  ε*v := mul_le_mul_of_nonneg_left hm4 hε.le
  have hreal : (a n:ℝ)  ≤  6*(m:ℝ)^4+110*(m:ℝ)^3 := by exact_mod_cast h
  change (a n:ℝ)/v  ≤  c+ε
  apply (div_le_iff₀ hv).mpr
  linarith

end Bevan

open Filter Topology Asymptotics
open OMA.S_oeis_a165885
namespace Bevan

private theorem charge_dual {r b W A m u : ℝ}
    (hr : 0 ≤ r) (hb : 0 ≤ b) (hcost : r*(r+1)+2*W ≤ 2*A)
    (hcover : m^2 ≤ 2*(r+1+2*b)*W) :
    u*m - u^4/8 - u^2*(1+2*b)/2 ≤ A := by
  have hz : 0 < r+1+2*b := by linarith
  have hw : 2*u*m - u^2*(r+1+2*b) ≤ 2*W := by
    apply le_of_mul_le_mul_right (a := r+1+2*b) _ hz
    nlinarith only [sq_nonneg (m-u*(r+1+2*b)), hcover]
  nlinarith only [hw, hcost, sq_nonneg (r-u^2/2), hr]

private theorem pow_six_rpow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x^(1/6:ℝ))^k = x^((k:ℝ)/6) := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  ring

private theorem normalized_lower {n : ℕ} (hn : 1 ≤ n)
    (finiteLower : ∀ n h : ℕ, ∃ r b W : ℕ, r*(r+1)+2*W ≤ 2*a n ∧ h*b ≤ a n ∧
       (n-2*h)*(n-2*h+1) ≤ 2*(r+1+2*b)*W) :
    3/4*(2:ℝ)^(1/3:ℝ) - 20/(n:ℝ)^(1/6:ℝ) ≤ (a n : ℝ)/(n:ℝ)^(4/3:ℝ) := by
  let x := (n:ℝ)^(1/6:ℝ)
  let c := (2:ℝ)^(1/3:ℝ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ x := Real.one_le_rpow hn' (by norm_num)
  have hx0 : 0 < x := by linarith
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc3 : c^3=2 := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hc2 : c ≤ 2 := by
    by_contra! h
    have hpow : (2:ℝ)^3 < c^3 := pow_lt_pow_left₀ h (by norm_num) (by decide)
    linarith
  have hc_sq : c^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc2) (show 0≤2+c by linarith)]
  have hn6 : x^6=(n:ℝ) := by
    dsimp [x]
    rw [pow_six_rpow (by positivity)]
    norm_num
  have hn8 : x^8=(n:ℝ)^(4/3:ℝ) := by
    dsimp [x]
    rw [pow_six_rpow (by positivity)]
    norm_num
  change 3/4*c - 20/x ≤ _
  rw [← hn8, le_div_iff₀ (by positivity)]
  by_cases hA : 2*x^8 ≤ (a n : ℝ)
  · have hh : 3/4*c -20/x ≤ 2 := by linarith [show 0≤20/x by positivity]
    exact le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) hA
  let h := ⌈x^5⌉₊
  obtain ⟨r,b,W,h1,h2,h3⟩ := finiteLower n h
  have hhL : x^5 ≤ (h:ℝ) := Nat.le_ceil _
  have hhU : (h:ℝ) ≤ x^5+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hr : 0 ≤ (r:ℝ) := by positivity
  have hb : 0 ≤ (b:ℝ) := by positivity
  have hcost : (r:ℝ)*(r+1)+2*(W:ℝ) ≤ 2*(a n:ℝ) := by exact_mod_cast h1
  have hcount : (h:ℝ)*(b:ℝ) ≤ (a n:ℝ) := by exact_mod_cast h2
  have hbU : (b:ℝ) ≤ 2*x^3 := by
    apply le_of_mul_le_mul_left (a := x^5) _ (by positivity)
    calc x^5*(b:ℝ) ≤ (h:ℝ)*(b:ℝ) := mul_le_mul_of_nonneg_right hhL hb
      _ ≤ (a n:ℝ) := hcount
      _ ≤ 2*x^8 := le_of_not_ge hA
      _ = _ := by ring
  let m := n-2*h
  have hm : (n:ℝ)-2*(h:ℝ) ≤ (m:ℝ) := by
    have t : n ≤ m+2*h := by dsimp [m]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast t)
  have hcoverN : m^2 ≤ 2*(r+1+2*b)*W :=
    le_trans (by dsimp [m]; nlinarith) h3
  have hcover : (m:ℝ)^2 ≤ 2*((r:ℝ)+1+2*(b:ℝ))*(W:ℝ) := by exact_mod_cast hcoverN
  have H := charge_dual (u:=c*x^2) hr hb hcost hcover
  have hmU : x^6 - 2*(x^5+1) ≤ (m:ℝ) := by linarith only [hn6,hhU,hm]
  have ht := mul_le_mul_of_nonneg_left hmU (show 0≤c*x^2 by positivity)
  have hB := mul_le_mul_of_nonneg_left hbU (show 0≤c^2*x^4 by positivity)
  have hxc : c^4=2*c := by linear_combination c*hc3
  have h7 : x^2 ≤ x^7 := pow_le_pow_right₀ hx (by decide)
  have h47 : x^4 ≤ x^7 := pow_le_pow_right₀ hx (by decide)
  have hlead : (3/4*c-20/x)*x^8=3/4*c*x^8-20*x^7 := by field_simp
  rw [hlead]
  nlinarith only [H, ht, hB, congrArg (fun y : ℝ => y*x^8) hxc,
    mul_le_mul_of_nonneg_right hc2 (show 0≤x^7 by positivity),
    mul_le_mul_of_nonneg_right hc2 (show 0≤x^2 by positivity),
    mul_le_mul_of_nonneg_right hc_sq (show 0≤x^7 by positivity),
    mul_le_mul_of_nonneg_right hc_sq (show 0≤x^4 by positivity), h7,h47]

theorem equivalent_of_bounds
    (finiteLower : ∀ n h : ℕ, ∃ r b W : ℕ, r*(r+1)+2*W ≤ 2*a n ∧ h*b ≤ a n ∧
       (n-2*h)*(n-2*h+1) ≤ 2*(r+1+2*b)*W)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
       (a n : ℝ)/(n:ℝ)^((4:ℝ)/3) ≤ 3/4*(2:ℝ)^((1:ℝ)/3)+ε) :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 3/4*(2:ℝ)^(1/3:ℝ)*(n:ℝ)^(4/3:ℝ)) := by
  let C := 3/4*(2:ℝ)^((1:ℝ)/3)
  have hC : 0 < C := by dsimp [C]; positivity
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => 20/(n:ℝ)^(1/6:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hpow.inv_tendsto_atTop.const_mul 20
  have hratio : Tendsto (fun n : ℕ => (a n : ℝ)/(n:ℝ)^(4/3:ℝ)) atTop (𝓝 C) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      filter_upwards [eventually_ge_atTop 1, herr.eventually_lt_const (show 0<C-l by linarith)] with n hn he
      have hlower := normalized_lower hn finiteLower
      change C-_ ≤ _ at hlower
      linarith
    · intro l hl
      filter_upwards [upper ((l-C)/2) (by linarith)] with n hn
      change _ ≤ C+_ at hn
      linarith
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have h := hratio.div_const C
    rw [div_self hC.ne'] at h
    convert h using 1
    ext n
    dsimp [C]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    dsimp
    positivity

end Bevan

theorem OMA.solution : type_of% @OMA.S_oeis_a165885.main :=
  Bevan.equivalent_of_bounds Bevan.finite_lower Bevan.upper_ratio
