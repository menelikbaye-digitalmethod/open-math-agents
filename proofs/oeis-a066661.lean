import OMAStatements.S_oeis_a066661

namespace OMA.S_oeis_a066661
open Filter Finset Real
open scoped Topology BigOperators
/-- Multiplication by a reduced numerator permutes residue classes. -/
private lemma rem_sum (t : ℚ) (a : ℤ) :
    ∑ i ∈ range t.den, ((i:ℤ)*t.num+a) % (t.den:ℤ) =
    ∑ i ∈ range t.den, (i:ℤ) := by
  let q := t.den
  have hq : 0<q := t.pos
  let : NeZero q := ⟨hq.ne'⟩
  let f (x : Fin q) : Fin q :=
    ⟨((x:ℕ)* (t.num:ZMod q) + (a:ZMod q)).val, ZMod.val_lt _⟩
  have hu : IsUnit (t.num:ZMod q) := by
    have hc := (Rat.isCoprime_num_den t).map (Int.castRingHom (ZMod q))
    have hc0 : IsCoprime (t.num:ZMod q) 0 := by simpa [q] using hc
    exact isCoprime_zero_right.mp hc0
  have hinj : Function.Injective f := by
    intro i j hij
    have hval := congrArg Fin.val hij
    change ((i:ℕ)*(t.num:ZMod q)+(a:ZMod q)).val =
      ((j:ℕ)*(t.num:ZMod q)+(a:ZMod q)).val at hval
    apply Fin.ext
    have he := congrArg (fun v : ℕ => (v:ZMod q)) hval
    simp only [ZMod.natCast_zmod_val,add_left_inj] at he
    have hv := congrArg ZMod.val (hu.mul_right_cancel he)
    simpa [ZMod.val_cast_of_lt i.isLt,ZMod.val_cast_of_lt j.isLt] using hv
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)
  have he := e.sum_comp (fun j => ((j:ℕ):ℤ))
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  change ∑ j : Fin q, ((j:ℕ)*t.num+a)%(q:ℤ) = ∑ j : Fin q, ((j:ℕ):ℤ)
  convert he using 1
  apply Fintype.sum_congr
  intro j
  change _ = ((((j:ℕ)*(t.num:ZMod q)+(a:ZMod q)).val:ℕ):ℤ)
  rw [← ZMod.val_intCast]
  simp

private lemma grid_int (t : ℚ) (a b : ℤ) :
    ∑ i ∈ range t.den, (((i:ℤ)*t.num+a)/t.den - ((i:ℤ)*t.num+b)/t.den) = a-b := by
  let q : ℤ := t.den
  have hq : q ≠ 0 := Int.ofNat_ne_zero.mpr t.den_nz
  apply mul_left_cancel₀ hq
  rw [Finset.mul_sum]
  have hi (i : ℕ) : q*(((i:ℤ)*t.num+a)/q-((i:ℤ)*t.num+b)/q) =
      (a-b) - ((i:ℤ)*t.num+a)%q + ((i:ℤ)*t.num+b)%q := by
    linear_combination Int.emod_add_mul_ediv ((i:ℤ)*t.num+a) q -
      Int.emod_add_mul_ediv ((i:ℤ)*t.num+b) q
  change ∑ i ∈ range t.den, q*(((i:ℤ)*t.num+a)/q-((i:ℤ)*t.num+b)/q) = _
  simp_rw [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib, q, rem_sum]
  simp [mul_sub]

private lemma grid_floor (t : ℚ) (a b : ℝ) :
    ∑ i ∈ range t.den, (⌊a+i*(t:ℝ)⌋ - ⌊b+i*(t:ℝ)⌋) =
    ⌊t.den*a⌋-⌊t.den*b⌋ := by
  have hx (v : ℝ) (i : ℕ) : ⌊v+i*(t:ℝ)⌋ =
      ((i:ℤ)*t.num+⌊t.den*v⌋)/(t.den:ℤ) := by
    have hd : (t.den:ℝ)≠0 := Nat.cast_ne_zero.mpr t.den_nz
    rw [show v+i*(t:ℝ)=(t.den*v+((i:ℤ)*t.num:ℤ))/t.den by
      rw [Rat.cast_def]; push_cast; field_simp, Int.floor_div_natCast,
      Int.floor_add_intCast, add_comm]
  simpa only [hx] using grid_int t ⌊t.den*a⌋ ⌊t.den*b⌋

/-- Error at most 1 for a complete period of a rational rotation. -/
private lemma grid_bound (t : ℚ) (a b : ℝ) :
    |(∑ i ∈ range t.den, (((⌊a+i*(t:ℝ)⌋:ℤ):ℝ) - (⌊b+i*(t:ℝ)⌋:ℤ))) -
      t.den*(a-b)| ≤ 1 := by
  have he := congrArg (fun k : ℤ => (k:ℝ)) (grid_floor t a b)
  push_cast at he
  rw [he,abs_le]
  constructor <;> linarith [Int.floor_le (t.den*a),Int.floor_le (t.den*b),
    Int.lt_floor_add_one (t.den*a),Int.lt_floor_add_one (t.den*b)]


private def seg (f : ℕ → ℝ) (s n : ℕ) : ℝ := ∑ i ∈ range n, f (s+i)

private lemma seg_add (f : ℕ → ℝ) (s q l : ℕ) :
    seg f s (q+l) = seg f s q + seg f (s+q) l := by
  simp [seg,Finset.sum_range_add,Nat.add_assoc]

/-- Successive rational blocks may have different lengths. The function b
charges each index at which a short denominator forces a single step. -/
private lemma adaptive (f b : ℕ → ℝ) (A B Q : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ j, 0 ≤ b j) (hf : ∀ j, A ≤ j → j < B → |f j| ≤ 1)
    (hp : ∀ s, A ≤ s → s+Q ≤ B → ∃ q, 0 < q ∧ q ≤ Q ∧
      |seg f s q| ≤ q*E+seg b s q) :
    ∀ l s, A ≤ s → s+l ≤ B → |seg f s l| ≤ l*E+seg b s l+Q := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro s hs hl
    by_cases h : Q ≤ l
    · obtain ⟨q,hq,hq',hblock⟩ := hp s hs (by omega)
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hq'.trans h)
      have ht := ih k (by omega) (s+q) (by omega) (by omega)
      rw [hk,seg_add,seg_add,Nat.cast_add]
      linarith [abs_add_le (seg f s q) (seg f (s+q) k)]
    · have h₁ : |seg f s l| ≤ l := by
        calc |seg f s l| ≤ ∑ i ∈ range l, |f (s+i)| := Finset.abs_sum_le_sum_abs _ _
             _ ≤ ∑ _ ∈ range l, (1:ℝ) := by
               apply Finset.sum_le_sum
               intro i hi
               have := mem_range.mp hi
               exact hf _ (by omega) (by omega)
             _ = _ := by simp
      have h₂ : 0 ≤ seg b s l := Finset.sum_nonneg (fun i _ => hb _)
      have h₃ : (l:ℝ) ≤ Q := by exact_mod_cast Nat.le_of_not_ge h
      nlinarith [mul_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l) hE]

private noncomputable def window (u v : ℕ → ℝ) (j : ℕ) : ℝ := (⌊u j⌋ : ℝ)-(⌊v j⌋ : ℝ)

/-- Sandwich individual floor differences between shifted rational grids. -/
private lemma grid_window (u v : ℕ → ℝ) (s : ℕ) (t : ℚ) (a w e : ℝ)
    (hu : ∀ i < t.den, |u (s+i)-(a+i*(t:ℝ))| ≤ e)
    (hv : ∀ i < t.den, |v (s+i)-(a-w+i*(t:ℝ))| ≤ e) :
    |seg (fun j => window u v j-w) s t.den| ≤ t.den*(2*e)+1 := by
  have hcomp (l r : ℝ) (h1 : ∀ i < t.den, l+i*(t:ℝ) ≤ u (s+i))
      (h2 : ∀ i < t.den, v (s+i) ≤ r+i*(t:ℝ)) :
      t.den*(l-r)-1 ≤ seg (window u v) s t.den := by
    have hlow := (abs_le.mp (grid_bound t l r)).1
    have hsum : (∑ i ∈ range t.den, ((⌊l+i*(t:ℝ)⌋:ℝ)-(⌊r+i*(t:ℝ)⌋:ℝ))) ≤ seg (window u v) s t.den := by
      apply Finset.sum_le_sum
      intro i hi
      exact sub_le_sub (by exact_mod_cast Int.floor_mono (h1 i (mem_range.mp hi))) (by exact_mod_cast Int.floor_mono (h2 i (mem_range.mp hi)))
    linarith
  have hlow := hcomp (a-e) (a-w+e) (fun i hi => by linarith [(abs_le.mp (hu i hi)).1]) (fun i hi => by linarith [(abs_le.mp (hv i hi)).2])
  have hup : seg (window u v) s t.den ≤ t.den*((a+e)-(a-w-e))+1 := by
    have hhigh := (abs_le.mp (grid_bound t (a+e) (a-w-e))).2
    have hsum : seg (window u v) s t.den ≤ ∑ i ∈ range t.den, ((⌊(a+e)+i*(t:ℝ)⌋:ℝ)-(⌊(a-w-e)+i*(t:ℝ)⌋:ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have H1 : u (s+i) ≤ (a+e)+i*(t:ℝ) := by linarith [(abs_le.mp (hu i (mem_range.mp hi))).2]
      have H2 : (a-w-e)+i*(t:ℝ) ≤ v (s+i) := by linarith [(abs_le.mp (hv i (mem_range.mp hi))).1]
      exact sub_le_sub (by exact_mod_cast Int.floor_mono H1) (by exact_mod_cast Int.floor_mono H2)
    linarith
  have heq : seg (fun j => window u v j - w) s t.den = seg (window u v) s t.den-t.den*w := by
    simp [seg, Finset.sum_sub_distrib]
  rw [heq,abs_le]
  constructor <;> linarith

private noncomputable def phase (x : ℝ) := x/log x-1/2
private noncomputable def slopeF (x : ℝ) := (log x-1)/(log x)^2
private noncomputable def curv (x : ℝ) := (2-log x)/(x*(log x)^3)
private noncomputable def ep (k b : ℝ) := (exp (log b/k)-1)⁻¹
private noncomputable def U (k : ℕ) := ep k k
private noncomputable def V (k : ℕ) := ep k (k+1)

private lemma hasPhase {x : ℝ} (hx : 1 < x) : HasDerivAt phase (slopeF x) x := by
  have hl := Real.log_pos hx
  have h := ((hasDerivAt_id x).div (Real.hasDerivAt_log (by linarith)) hl.ne').sub_const (1/2:ℝ)
  apply h.congr_deriv
  simp [slopeF,show x≠0 by linarith]

private lemma hasSlope {x : ℝ} (hx : 1 < x) : HasDerivAt slopeF (curv x) x := by
  have hl := Real.log_pos hx
  have hg := Real.hasDerivAt_log (show x≠0 by linarith)
  have h := (hg.sub_const 1).div (hg.pow 2) (pow_ne_zero _ hl.ne')
  apply h.congr_deriv
  simp [curv]
  field_simp [hl.ne', show x≠0 by linarith]
  ring

private lemma mvt' (f g : ℝ → ℝ) {a b : ℝ} (h : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) :
    ∃ z ∈ Set.Icc a b, f b-f a = (b-a)*g z := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨_,⟨le_rfl,le_rfl⟩,by ring⟩
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f g h
    (fun x hx => (hd _ hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le,hx.2.le⟩)
  exact ⟨z,⟨hz.1.le,hz.2.le⟩,by field_simp [sub_ne_zero.mpr h.ne'] at hz'; linarith⟩

private lemma taylor_bounds (A B c C : ℝ) (hA : 1 < A) (hc : 0 ≤ c)
    (hh : ∀ z∈Set.Icc A B, c ≤ -curv z ∧ -curv z ≤ C) {x y : ℝ}
    (hx : A ≤ x) (hy : y ≤ B) (hxy : x ≤ y) :
    c*(y-x) ≤ slopeF x-slopeF y ∧
    |phase y-phase x-(y-x)*slopeF x| ≤ C*(y-x)^2 := by
  have hs (z : ℝ) (hz : x≤z) (hz' : z≤y) :
      c*(z-x) ≤ slopeF x-slopeF z ∧ slopeF x-slopeF z ≤ C*(z-x) := by
    obtain ⟨t,ht,he⟩ := mvt' slopeF curv hz (fun t ht => hasSlope (by linarith [ht.1]))
    obtain ⟨h1,h2⟩ := hh t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hz),
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hz)]
  refine ⟨(hs y hxy le_rfl).1,?_⟩
  obtain ⟨z,hz,h⟩ := mvt' phase slopeF hxy (fun t ht => hasPhase (by linarith [ht.1]))
  have h₁ := (hs z hz.1 hz.2).2
  have h₂ := (hs z hz.1 hz.2).1
  have hC : 0 ≤ C := le_trans hc (le_trans (hh x ⟨hx,by linarith⟩).1 (hh x ⟨hx,by linarith⟩).2)
  have h₃ : 0 ≤ slopeF x-slopeF z := (mul_nonneg hc (sub_nonneg.mpr hz.1)).trans h₂
  have h₄ : slopeF x-slopeF z ≤ C*(y-x) := h₁.trans (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hC)
  rw [h,abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hxy) h₃,
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h₄),
    mul_nonneg hC (sq_nonneg (y-x))]


private lemma inv_exp_error {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    |(exp t-1)⁻¹-(t⁻¹-1/2)| ≤ 2*t := by
  have hl : t ≤ exp t-1 := by linarith [Real.add_one_le_exp t]
  have he : |exp t-(1+t+t^2/2)| ≤ t^3 := by
    have h := Real.exp_bound (abs_of_pos ht ▸ ht') (by decide : 0 < 3)
    norm_num [Finset.sum_range_succ,abs_of_pos ht, Nat.factorial] at h
    apply h.trans
    nlinarith [pow_nonneg ht.le 3]
  let y := exp t-1
  have hy : 0 < y := by dsimp [y]; linarith
  let r := exp t-(1+t+t^2/2)
  have hf : (exp t-1)⁻¹-(t⁻¹-1/2)=(t^3/4+(t/2-1)*r)/(t*y) := by
    dsimp [r,y] at *
    field_simp
    ring
  rw [hf,abs_div,abs_of_pos (mul_pos ht hy),div_le_iff₀ (mul_pos ht hy)]
  have hr : |r| ≤ t^3 := he
  have hfac : |t/2-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hnum := abs_add_le (t^3/4) ((t/2-1)*r)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t^3/4)] at hnum
  have hb := mul_le_mul hfac hr (abs_nonneg _) (by norm_num)
  dsimp [y]
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hl), pow_nonneg ht.le 3]

private lemma pow_window_iff {m k : ℕ} (hm : 0 < m) (hk : 1 < k) :
    ⌊(1+1/(m:ℝ))^k⌋=(k:ℤ) ↔ V k < m ∧ (m:ℝ) ≤ U k := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hk' : 1 < (k:ℝ) := by exact_mod_cast hk
  have hb : 0 < 1+1/(m:ℝ) := by positivity
  have h (b : ℝ) (h1 : 1 < b) :
      (b ≤ (1+1/(m:ℝ))^k ↔ (m:ℝ) ≤ ep k b) := by
    have hb' := Real.log_pos h1
    have hpos : 0 < exp (log b/k) - 1 := by rw [sub_pos,Real.one_lt_exp_iff]; positivity
    rw [← Real.log_le_log_iff (by linarith) (pow_pos hb _),Real.log_pow,
      ← div_le_iff₀' (show (0:ℝ)<k by linarith), ←Real.exp_le_exp,Real.exp_log hb]
    unfold ep
    rw [le_inv_comm₀ hm' hpos]
    simp only [one_div]
    constructor <;> intro hh <;> linarith
  rw [Int.floor_eq_iff]
  push_cast
  rw [h _ hk',←not_le, h _ (by linarith)]
  simp only [not_le,U,V,and_comm]



private noncomputable def flag (d : ℕ → ℝ) (Q : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  if |d k-r| ≤ 1/Q then 1 else 0

private def fractions (R : ℕ) := (range R) ×ˢ (range (R+1))

private noncomputable def badMass (d : ℕ → ℝ) (Q R k : ℕ) : ℝ :=
  ∑ v ∈ fractions R, flag d Q ((v.2:ℝ)/v.1) k

private lemma flag_bound (d : ℕ → ℝ) (Q A l : ℕ) (r c : ℝ) (hc : 0 < c)
    (h : ∀ i j : ℕ, i ≤ j → j < l → c*((j:ℝ)-i) ≤ d (A+i)-d (A+j)) :
    seg (flag d Q r) A l ≤ 2/(Q*c)+1 := by
  let S := {i ∈ range l | |d (A+i)-r| ≤ 1/Q}
  have hseg : seg (flag d Q r) A l = (S.card:ℝ) := by
    simp [seg,flag,S,sum_boole]
  rw [hseg]
  rcases S.eq_empty_or_nonempty with h0 | hS
  · simp only [h0,card_empty,Nat.cast_zero]
    positivity
  · let i := S.min' hS
    let j := S.max' hS
    have hi : i∈S := S.min'_mem hS
    have hj : j∈S := S.max'_mem hS
    have hij : i≤j := S.min'_le j hj
    have hs : S ⊆ Icc i j := fun k hk => mem_Icc.mpr ⟨S.min'_le k hk,S.le_max' k hk⟩
    have hcard := card_le_card hs
    rw [Nat.card_Icc] at hcard
    have hcard' : (S.card:ℝ) ≤ (j:ℝ)-i+1 := by
      zify at hcard; push_cast [show i ≤ j+1 by omega] at hcard; exact_mod_cast (by linarith : (S.card:ℤ) ≤ (j:ℤ)-i+1)
    have hc' := h i j hij (mem_range.mp (mem_filter.mp hj).1)
    have hi' := (abs_le.mp (mem_filter.mp hi).2).2
    have hj' := (abs_le.mp (mem_filter.mp hj).2).1
    have hl : (j:ℝ)-i ≤ (2/Q)/c := (le_div_iff₀ hc).mpr (by rw [mul_comm,show (2:ℝ)/Q=1/Q+1/Q by ring]; linarith)
    rw [← div_div]
    linarith

private lemma exceptional_bound (d : ℕ → ℝ) (Q R A l : ℕ) (c : ℝ) (hc : 0 < c)
    (h : ∀ i j : ℕ, i≤j → j<l → c*((j:ℝ)-i) ≤ d (A+i)-d (A+j)) :
    seg (badMass d Q R) A l ≤ R*(R+1)*(2/(Q*c)+1) := by
  unfold seg badMass
  rw [Finset.sum_comm]
  have hsum := Finset.sum_le_sum (s:=fractions R) (fun v _ =>
    flag_bound d Q A l ((v.2:ℝ)/v.1) c hc h)
  simpa [seg,fractions,mul_add] using hsum

private lemma bad_nonneg (d : ℕ → ℝ) (Q R k : ℕ) : 0 ≤ badMass d Q R k :=
  sum_nonneg (fun i _ => by unfold flag; split <;> norm_num)

private lemma denom_small (d : ℕ → ℝ) (s R Q : ℕ) (t : ℚ) (hQ : 0 < Q)
    (hd : d s ∈ Set.Icc 0 1) (he : |d s - (t:ℝ)| ≤ 1 / ((Q+1)*t.den))
    (ht : t.den < R) : 1 ≤ badMass d Q R s := by
  have hp := t.pos
  have hp' : (0:ℝ) < t.den := by exact_mod_cast hp
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have herr : |d s*t.den-t.num| ≤ 1/(Q+1) := by
    have h1 := mul_le_mul_of_nonneg_right he hp'.le
    rw [Rat.cast_def] at h1
    have ha : |d s*t.den-t.num| = |d s-(t.num:ℝ)/t.den| * (t.den:ℝ) := by
      calc _ = |(d s-(t.num:ℝ)/t.den)*t.den| := by congr 1; field_simp
           _ = _ := by rw [abs_mul,abs_of_pos hp']
    rw [ha]
    refine h1.trans_eq ?_
    field_simp
  have hlt : (1:ℝ)/(Q+1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hn : 0 ≤ t.num := by
    by_contra! h
    have h' : (t.num:ℝ) ≤ -1 := by exact_mod_cast (show t.num ≤ -1 by omega)
    nlinarith [hd.1,(abs_le.mp herr).2,mul_nonneg hd.1 hp'.le]
  have hn' : t.num ≤ (t.den:ℤ) := by
    by_contra! h
    have h' : (t.den:ℝ)+1 ≤ t.num := by exact_mod_cast (show (t.den:ℤ)+1 ≤ t.num by omega)
    nlinarith [hd.2,(abs_le.mp herr).1,mul_nonneg (sub_nonneg.mpr hd.2) hp'.le]
  have hs' : flag d Q ((t.num.toNat:ℝ)/t.den) s = 1 := by
    apply if_pos
    have hcast : (t.num.toNat:ℝ) = t.num := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hcast,← Rat.cast_def]
    refine he.trans (one_div_le_one_div_of_le hQ' ?_)
    have hh : (1:ℝ)≤t.den := by exact_mod_cast hp
    nlinarith
  have hs := Finset.single_le_sum (f:=fun v : ℕ×ℕ => flag d Q ((v.2:ℝ)/v.1) s)
    (fun i _ => by unfold flag; split <;> norm_num)
    (show (t.den,t.num.toNat) ∈ fractions R by simp [fractions, ht,show t.num.toNat < R+1 by omega])
  exact hs' ▸ hs


private lemma finite_estimate (u v F D : ℕ → ℝ) (A L Q R : ℕ) (w e c : ℝ)
    (hQ : 0 < Q) (hR : 0 < R) (he : 0 ≤ e) (hc : 0 < c)
    (hw : ∀ j, A ≤ j → j < A+L → |window u v j-w| ≤ 1)
    (hd : ∀ j, A ≤ j → j < A+L → D j ∈ Set.Icc 0 1)
    (hh : ∀ i j : ℕ, i ≤ j → j < L → c*((j:ℝ)-i) ≤ D (A+i)-D (A+j))
    (hlin : ∀ s i : ℕ, A ≤ s → s+i < A+L → i < Q →
      |u (s+i)-(F s+i*D s)| ≤ e ∧ |v (s+i)-(F s-w+i*D s)| ≤ e) :
    |seg (fun j => window u v j-w) A L| ≤
    L*(2*(e+1/Q)+1/R)+R*(R+1)*(2/(Q*c)+1)+Q := by
  let E : ℝ := 2*(e+1/Q)+1/R
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply le_trans (adaptive (fun j => window u v j-w) (badMass D Q R) A (A+L) Q E hE
    (bad_nonneg D Q R) hw ?_ L A le_rfl le_rfl)
  · linarith [exceptional_bound D Q R A L c hc hh]
  intro s hA hB
  obtain ⟨t,ht,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le (D s) hQ
  by_cases h : t.den < R
  · refine ⟨1,by decide,hQ,?_⟩
    have hb := denom_small D s R Q t hQ (hd s hA (by omega)) ht h
    simp only [seg,range_one,sum_singleton,add_zero,Nat.cast_one,one_mul]
    linarith [hw s hA (by omega)]
  · refine ⟨t.den,t.pos,hden,?_⟩
    have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
    have hden' : (0:ℝ) < t.den := by exact_mod_cast t.pos
    have ht' (i : ℕ) (hi : i < t.den) :
        |i*D s-i*(t:ℝ)| ≤ 1/Q := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      calc (i:ℝ)*|D s-(t:ℝ)| ≤ t.den*(1/((Q+1)*t.den)) :=
          mul_le_mul (by exact_mod_cast hi.le) ht (abs_nonneg _) hden'.le
           _ = 1/(Q+1) := by field_simp
           _ ≤ _ := one_div_le_one_div_of_le hQ' (by linarith)
    have hup (i : ℕ) (hi : i < t.den) := (hlin s i hA (by omega) (by omega)).1
    have hlo (i : ℕ) (hi : i < t.den) := (hlin s i hA (by omega) (by omega)).2
    have hg := grid_window u v s t (F s) w (e+1/Q)
      (fun i hi => by
        rw [show u (s+i)-(F s+i*(t:ℝ))=(u (s+i)-(F s+i*D s))+(i*D s-i*(t:ℝ)) by ring]
        exact (abs_add_le ..).trans (add_le_add (hup i hi) (ht' i hi)))
      (fun i hi => by
        rw [show v (s+i)-(F s-w+i*(t:ℝ))=(v (s+i)-(F s-w+i*D s))+(i*D s-i*(t:ℝ)) by ring]
        exact (abs_add_le ..).trans (add_le_add (hlo i hi) (ht' i hi)))
    have hR' : (0:ℝ) < R := by exact_mod_cast hR
    have h1 : (1:ℝ) ≤ t.den*(1/R) := by rw [←div_eq_mul_one_div,one_le_div hR']; exact_mod_cast Nat.le_of_not_gt h
    have hpos : 0 ≤ seg (badMass D Q R) s t.den := Finset.sum_nonneg (fun _ _ => bad_nonneg ..)
    dsimp [E]
    linarith


/-- For k>1, the width between the two leading endpoint approximations. -/
private noncomputable def gap (x : ℝ) := x*(log (x+1)-log x)/(log x*log (x+1))

private lemma gap_eq {x : ℝ} (hx : 1 < x) : x/log x-x/log (x+1) = gap x := by
  have h1 := log_pos hx
  have h2 := log_pos (show 1<x+1 by linarith)
  unfold gap
  field_simp

private lemma log_numerator {x : ℝ} (hx : 1 < x) :
    1-1/x ≤ x*(log (x+1)-log x) ∧ x*(log (x+1)-log x) ≤ 1 := by
  have hp : 0 < x := by linarith
  rw [← log_div (by linarith) hp.ne']
  have h := one_sub_inv_le_log_of_pos (show 0 < (x+1)/x by positivity)
  have h' := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  constructor
  · have hm := mul_le_mul_of_nonneg_left h hp.le
    refine le_trans ?_ hm
    field_simp
    nlinarith
  · refine (mul_le_mul_of_nonneg_left h' hp.le).trans ?_
    field_simp
    linarith

/-- Uniform bounds on the endpoints for an interval of indices with
b ≤ log k ≤ H and log(k+1) ≤ H+1. -/
private lemma end_bounds (A b H : ℝ) (k : ℕ) (hA : 1 < A) (hAk : A ≤ k)
    (hb : 1 ≤ b) (hbH : b ≤ H) (hl : b ≤ log k) (hH : log (k+1) ≤ H+1)
    (he : H+1 ≤ A) :
    |U k-phase k| ≤ 2*(H+1)/A ∧
    |V k-(phase k-1/H^2)| ≤ 2*(H+1)/A+
      (1/b^2-(1-1/A)/(H+1)^2) := by
  have hk : (1:ℝ)<k := by linarith
  have hk0 : (0:ℝ)<k := by linarith
  have hh : 0 < H := by linarith
  have hb0 : 0 < b := by linarith
  have hl' : log (k:ℝ) ≤ log ((k:ℝ)+1) := log_le_log hk0 (by linarith)
  have hE (y : ℝ) (hy : log k ≤ log y) (hy' : log y ≤ H+1) :
      |ep k y-((k:ℝ)/log y-1/2)| ≤ 2*(H+1)/A := by
    have h := inv_exp_error (show 0 < log y/k by apply div_pos <;> linarith)
      (show log y/k ≤ 1 by apply (div_le_one hk0).mpr; linarith)
    unfold ep
    rw [inv_div] at h
    refine h.trans ?_
    rw [← mul_div_assoc]
    apply div_le_div₀ _ _ (by linarith : 0<A) hAk <;> linarith
  have hG := log_numerator hk
  have hlo : (1-1/A)/(H+1)^2 ≤ gap k := by
    unfold gap
    apply div_le_div₀ <;> try positivity
    · refine (sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hAk) _).trans hG.1
    · exact mul_pos (by linarith) (by linarith)
    · rw [sq]
      exact mul_le_mul (hl'.trans hH) hH (by linarith) (by linarith)
  have hup : gap k ≤ 1/b^2 := by
    unfold gap
    apply div_le_div₀ (by norm_num) hG.2 (by positivity)
    rw [sq]
    exact mul_le_mul hl (hl.trans hl') (by linarith) (by linarith)
  have hbase1 : (1-1/A)/(H+1)^2 ≤ 1/H^2 := by
    apply div_le_div₀ (by norm_num) (by linarith [show 0 < 1/A by positivity]) (by positivity)
    nlinarith
  have hbase2 : 1/H^2 ≤ 1/b^2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (H-b)])
  refine ⟨hE k le_rfl (hl'.trans hH),?_⟩
  have hv := hE (k+1) hl' hH
  have hg : |gap k-1/H^2| ≤ 1/b^2-(1-1/A)/(H+1)^2 := by rw [abs_le]; constructor <;> linarith
  have hd := gap_eq hk
  change |ep k (k+1)-(phase k-1/H^2)| ≤ _
  rw [show ep k (k+1)-(phase k-1/H^2) =
    (ep k (k+1)-(k/log (k+1)-1/2))-(gap k-1/H^2) by unfold phase; linarith]
  exact (abs_sub _ _).trans (add_le_add hv hg)

private lemma curvature_bounds (A B H x : ℝ) (hA : 1 < A) (hx : A ≤ x)
    (hx' : x ≤ B) (h₁ : 4 ≤ log x) (h₂ : log x ≤ H) :
    1/(2*B*H^2) ≤ -curv x ∧ -curv x ≤ 1/A := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hX : 0 < log x := by linarith
  have hH : 0 < H := by linarith
  have hpos : 0 < x*(log x)^3 := by positivity
  have hother : 0 < 2*B*H^2 := by positivity
  have ha : 0 < A := by linarith
  rw [curv,←neg_div]
  constructor
  · rw [div_le_div_iff₀ hother hpos]
    have hlog : (log x)^2 ≤ H^2 := by nlinarith [sq_nonneg (H-log x)]
    calc 1*(x*log x^3) = x*(log x)^2*log x := by ring
         _ ≤ B*H^2*(2*(log x-2)) := mul_le_mul
             (mul_le_mul hx' hlog (by positivity) (by linarith)) (by linarith) (by linarith) (by positivity)
         _ = _ := by ring
  · rw [div_le_div_iff₀ hpos ha]
    have hl : log x ≤ log x^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ (log x)^2 by nlinarith [sq_nonneg (log x-1)])) (show 0 ≤ log x by linarith)]
    nlinarith [mul_le_mul hx (show -(2-log x) ≤ log x^3 by linarith) (by linarith : 0 ≤ -(2-log x)) (by linarith : 0 ≤ x)]


private noncomputable def H (K : ℕ) := log K
private noncomputable def base (K : ℕ) := ⌊H K⌋₊+1
private noncomputable def cut (K : ℕ) := ⌊(K:ℝ)/(H K)^4⌋₊+1
private noncomputable def lowLog (K : ℕ) := H K-4*log (H K)
private noncomputable def Ewin (K : ℕ) := 2*(H K+1)/cut K +
    (1/(lowLog K)^2 - (1-1/(cut K:ℝ))/(H K+1)^2)
private noncomputable def epsLin (K : ℕ) := Ewin K+(base K:ℝ)^28/cut K

private lemma Htop : Tendsto H atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private lemma Xtop : Tendsto (fun K : ℕ => (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
private lemma Hpos : ∀ᶠ K in atTop, 0 < H K := Htop.eventually_gt_atTop 0
private lemma Xpos : ∀ᶠ K in atTop, (0:ℝ) < (K:ℕ) := Xtop.eventually_gt_atTop 0

private lemma logpow_vanish (n : ℕ) :
    Tendsto (fun K : ℕ => H K^n/K) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (n:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero).comp Xtop
  simpa [H,Function.comp_def] using h

private lemma Btop : Tendsto (fun K => (base K:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ Htop
  exact Eventually.of_forall (fun K => by simpa [base] using (Nat.lt_floor_add_one (H K)).le)

private lemma Bratio : Tendsto (fun K => (base K:ℝ)/H K) atTop (𝓝 1) := by
  have h := (tendsto_nat_floor_div_atTop (R:=ℝ)).comp Htop
  simpa [base,Function.comp_def,add_div] using h.add (Htop.const_div_atTop 1)

private lemma HBratio : Tendsto (fun K => H K/(base K:ℝ)) atTop (𝓝 1) := by
  simpa [inv_div] using Bratio.inv₀ (by norm_num)

private lemma lowRatio : Tendsto (fun K => lowLog K/H K) atTop (𝓝 1) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Htop
  apply Tendsto.congr' _ (show Tendsto (fun K => 1-4*(log (H K)/H K)) atTop (𝓝 1) by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (h.const_mul 4))
  filter_upwards [Hpos] with K hK
  unfold lowLog
  field_simp

private lemma lowTop : Tendsto lowLog atTop atTop := by
  have h := lowRatio.pos_mul_atTop (by norm_num) Htop
  apply h.congr'
  filter_upwards [Hpos] with K hK
  field_simp

private lemma mixedK (i j : ℕ) :
    Tendsto (fun K => (base K:ℝ)^i * H K^j / (K:ℝ)) atTop (𝓝 0) := by
  have h := (Bratio.pow i).mul (logpow_vanish (i+j))
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [Hpos,Xpos] with K hH hX
  rw [pow_add,div_pow]
  field_simp

private lemma mixedA (i j : ℕ) :
    Tendsto (fun K => (base K:ℝ)^i * H K^j / (cut K:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (mixedK i (j+4))
  · filter_upwards [Hpos] with K hH
    positivity
  · filter_upwards [Hpos,Xpos] with K hH hK
    have ha : (K:ℝ)/(H K)^4 ≤ cut K := by simpa [cut] using (Nat.lt_floor_add_one ((K:ℝ)/(H K)^4)).le
    have hc : 0 < (cut K:ℝ) := by dsimp [cut]; positivity
    rw [div_le_div_iff₀ hc hK]
    have hh := (div_le_iff₀ (pow_pos hH 4)).mp ha
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (base K:ℝ)^i * H K^j)]

private lemma cutTop : Tendsto (fun K => (cut K:ℝ)) atTop atTop := by
  have hg : Tendsto (fun K : ℕ => H K^4/K) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨logpow_vanish 4,by filter_upwards [Hpos,Xpos] with K hH hK; exact div_pos (pow_pos hH 4) hK⟩
  have h := hg.inv_tendsto_nhdsGT_zero
  apply tendsto_atTop_mono' atTop _ h
  filter_upwards with K
  simpa [inv_div,cut] using (Nat.lt_floor_add_one ((K:ℝ)/(H K)^4)).le

private lemma cutSize :
    Tendsto (fun K => ((cut K:ℝ)*H K^2)/(K:ℝ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun K => (H K)⁻¹^2+H K^2/(K:ℝ)) atTop (𝓝 0) := by
    simpa using (Htop.inv_tendsto_atTop.pow 2).add (logpow_vanish 2)
  apply squeeze_zero' _ _ hupper
  · filter_upwards [Hpos] with K hK
    positivity
  · filter_upwards [Hpos,Xpos] with K hH hK
    have hc : (cut K:ℝ) ≤ (K:ℝ)/H K^4+1 := by
      simpa [cut] using add_le_add_right (Nat.floor_le (by positivity : 0 ≤ (K:ℝ)/H K^4)) 1
    calc (cut K:ℝ)*H K^2/K ≤ ((K:ℝ)/H K^4+1)*H K^2/K := by gcongr
         _ = _ := by field_simp


private lemma winErr : Tendsto (fun K => Ewin K*H K^2) atTop (𝓝 0) := by
  have hb := (lowRatio.inv₀ (by norm_num)).pow 2
  have hh : Tendsto (fun K => H K/(H K+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).add (Htop.inv_tendsto_atTop)
    apply Tendsto.congr' _ (by simpa using h.inv₀ (by norm_num))
    filter_upwards [Hpos] with K hK
    field_simp
  have hc := (tendsto_const_nhds (x:=(1:ℝ))).sub cutTop.inv_tendsto_atTop
  have h := (((mixedA 0 3).add (mixedA 0 2)).const_mul 2).add
    (hb.sub (hc.mul (hh.pow 2)))
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [Hpos,lowTop.eventually_gt_atTop 0,cutTop.eventually_gt_atTop 0] with K hK hb' hc'
  unfold Ewin
  field_simp

private lemma linErr : Tendsto (fun K => epsLin K*H K^2) atTop (𝓝 0) := by
  apply Tendsto.congr' _ (by simpa using winErr.add (mixedA 28 2))
  filter_upwards with K
  dsimp [epsLin]
  ring

private lemma invBase (p : ℕ) (hp : 0<p) :
    Tendsto (fun K => 1/(base K:ℝ)^p) atTop (𝓝 0) := by
  simpa [one_div,zero_pow hp.ne'] using Btop.inv_tendsto_atTop.pow p

private lemma ratErr : Tendsto (fun K => 2*(epsLin K+1/(base K:ℝ)^14)*H K^2+
    H K^2/(base K:ℝ)^4) atTop (𝓝 0) := by
  have h := ((linErr.add ((HBratio.pow 2).mul (invBase 12 (by norm_num)))).const_mul 2).add
    ((HBratio.pow 2).mul (invBase 2 (by norm_num)))
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [Btop.eventually_gt_atTop 0] with K hB
  field_simp

private noncomputable def badErr (K : ℕ) : ℝ :=
  (base K:ℝ)^4*((base K:ℝ)^4+1)*(2/((base K:ℝ)^14*(1/(2*K*(H K)^2)))+1)

private lemma smallBad : Tendsto (fun K => (badErr K+(base K:ℝ)^14)*H K^2/(K:ℝ)) atTop (𝓝 0) := by
  have hmain := ((HBratio.pow 4).mul ((invBase 2 (by norm_num)).add (invBase 6 (by norm_num)))).const_mul 4
  have h := ((hmain.add (mixedK 8 2)).add (mixedK 4 2)).add (mixedK 14 2)
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [Xpos,Hpos,Btop.eventually_gt_atTop 0] with K hK hl hb
  unfold badErr
  field_simp
  ring

private lemma cutRel : Tendsto (fun K => (cut K:ℝ)/K) atTop (𝓝 0) := by
  apply Tendsto.congr' _ (by simpa using cutSize.mul (Htop.inv_tendsto_atTop.pow 2))
  filter_upwards [Hpos] with K hK
  field_simp

private lemma scaleFacts : ∀ᶠ K in atTop,
    4 ≤ lowLog K ∧ lowLog K ≤ H K ∧ H K+1 ≤ cut K ∧ 1 < (cut K:ℝ) ∧ cut K ≤ K := by
  have h := (mixedA 0 1).add (mixedA 0 0)
  have hh : Tendsto (fun K => (H K+1)/(cut K:ℝ)) atTop (𝓝 0) := by simpa [add_div] using h
  filter_upwards [lowTop.eventually_ge_atTop 4, Htop.eventually_ge_atTop 1,
    hh.eventually_lt_const (by norm_num : (0:ℝ)<1),cutTop.eventually_gt_atTop 1,
    cutRel.eventually_lt_const (by norm_num : (0:ℝ)<1),Xpos] with K hL hH hc hcut hK hp
  have hcc : 0 < (cut K:ℝ) := by linarith
  refine ⟨hL,?_,(div_lt_one hcc).mp hc |>.le,hcut,?_⟩
  · unfold lowLog
    linarith [log_nonneg hH]
  · exact_mod_cast ((div_lt_one hp).mp hK).le

private lemma log_bounds (K : ℕ) (hK : 0 < (K:ℝ)) (hH : 0 < H K) {x : ℝ}
    (hx : cut K ≤ x) (hy : x ≤ K) : lowLog K ≤ log x ∧ log x ≤ H K := by
  have h : (K:ℝ)/(H K)^4 ≤ cut K := by simpa [cut] using (Nat.lt_floor_add_one ((K:ℝ)/(H K)^4)).le
  have hy' : 0 < (K:ℝ)/(H K)^4 := by positivity
  have hh := log_le_log hy' (h.trans hx)
  rw [log_div hK.ne' (pow_ne_zero _ hH.ne'),log_pow] at hh
  exact ⟨by simpa [lowLog,H] using hh,log_le_log (by linarith) hy⟩


private lemma ordered_end {k : ℕ} (hk : (1:ℝ) < k) : V k ≤ U k := by
  have h : 0 < exp (log (k:ℝ)/k)-1 := by rw [sub_pos,one_lt_exp_iff]; exact div_pos (log_pos hk) (by linarith)
  unfold V U ep
  apply inv_anti₀ h
  exact sub_le_sub_right (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (log_le_log (by linarith) (by linarith)) (by linarith))) 1

private lemma coreEnds : ∀ᶠ K in atTop, ∀ k : ℕ, cut K ≤ k → k < K →
    |U k-phase k| ≤ Ewin K ∧ |V k-(phase k-1/H K^2)| ≤ Ewin K ∧
    0 ≤ window U V k ∧ window U V k ≤ 1 := by
  have hsmall : Tendsto Ewin atTop (𝓝 0) := by
    apply Tendsto.congr' _ (by simpa using winErr.mul (Htop.inv_tendsto_atTop.pow 2))
    filter_upwards [Hpos] with K hK
    field_simp
  have hW : Tendsto (fun K => 1/H K^2) atTop (𝓝 0) := by simpa [one_div] using Htop.inv_tendsto_atTop.pow 2
  filter_upwards [scaleFacts,Hpos,Xpos,hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    hW.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with K hsc hH hK he hw
  obtain ⟨hb,hbl,hcut,hca,_⟩ := hsc
  intro k hk hk'
  have h := log_bounds K hK hH (show (cut K:ℝ) ≤ k by exact_mod_cast hk) (show (k:ℝ) ≤ K by exact_mod_cast hk'.le)
  have hlog' : log ((k:ℝ)+1) ≤ H K := log_le_log (by positivity) (by exact_mod_cast hk')
  have H1 := end_bounds (cut K) (lowLog K) (H K) k hca (by exact_mod_cast hk) (by linarith) hbl h.1 (by linarith) hcut
  have hdoub : (1/(lowLog K)^2 - (1-1/(cut K:ℝ))/(H K+1)^2) ≥ 0 := by
    have ha : (0:ℝ) < cut K := by linarith
    have h1 : (1-1/(cut K:ℝ))/(H K+1)^2 ≤ 1/(H K+1)^2 := by gcongr; linarith [show (0:ℝ) < 1/(cut K:ℝ) by positivity]
    have h2 := one_div_le_one_div_of_le (by positivity : 0 < (lowLog K)^2)
      (show (lowLog K)^2 ≤ (H K+1)^2 by nlinarith [sq_nonneg (H K+1-lowLog K)])
    linarith
  have hU : |U k-phase k| ≤ Ewin K := by unfold Ewin; linarith [H1.1]
  have hV : |V k-(phase k-1/H K^2)| ≤ Ewin K := H1.2
  have hVk := ordered_end (k:=k) (hca.trans_le (by exact_mod_cast hk))
  refine ⟨hU,hV,sub_nonneg.mpr (by exact_mod_cast Int.floor_mono hVk),?_⟩
  have hUV : U k-V k < 1 := by linarith [(abs_le.mp hU).2,(abs_le.mp hV).1]
  have hfloor : ((⌊U k⌋:ℤ):ℝ) < (⌊V k⌋:ℝ)+2 := by linarith [Int.floor_le (U k),Int.lt_floor_add_one (V k)]
  have hfloor' : ⌊U k⌋ < ⌊V k⌋+2 := by exact_mod_cast hfloor
  change (⌊U k⌋:ℝ)-(⌊V k⌋:ℝ) ≤ 1
  exact_mod_cast (show ⌊U k⌋-⌊V k⌋ ≤ 1 by omega)

private lemma cutLT : ∀ᶠ K in atTop, cut K < K := by
  filter_upwards [cutRel.eventually_lt_const (by norm_num : (0:ℝ)<1), Xpos] with K h hh
  exact_mod_cast (div_lt_one hh).mp h

private lemma windowBound : ∀ᶠ k in atTop, 0 ≤ window U V k ∧ window U V k ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [ht.eventually coreEnds,ht.eventually cutLT] with k h h'
  exact (h k (by omega) (by omega)).2.2

private lemma coreEstimate : ∀ᶠ K in atTop,
    |seg (fun j => window U V j-1/H K^2) (cut K) (K-cut K)| ≤
    (K:ℝ)*(2*(epsLin K+1/(base K:ℝ)^14)+1/(base K:ℝ)^4)+badErr K+(base K:ℝ)^14 := by
  filter_upwards [scaleFacts,Hpos,Xpos,coreEnds,cutLT] with K hsc hH hK hEnds hcut
  obtain ⟨hlo,hlH,hA,hA',hAK⟩ := hsc
  have hA0 : 0 < (cut K:ℝ) := by linarith
  have hrs : 0 < base K := Nat.succ_pos _
  let Q := base K^14
  let R := base K^4
  let A := cut K
  let c := 1/(2*K*H K^2)
  have hc : (0:ℝ)<c := by dsimp [c]; positivity
  have hB : A+(K-A)=K := Nat.add_sub_of_le hAK
  have hcurv (x : ℝ) (hx : x ∈ Set.Icc (A:ℝ) (K:ℝ)) :
      c ≤ -curv x ∧ -curv x ≤ 1/(A:ℝ) := by
    obtain ⟨hl,hh⟩ := log_bounds K hK hH hx.1 hx.2
    exact curvature_bounds _ _ _ _ hA' hx.1 hx.2 (by linarith) hh
  have hE : 0 ≤ epsLin K := by
    unfold epsLin
    exact add_nonneg ((abs_nonneg _).trans (hEnds _ le_rfl hcut).1) (by positivity)
  have hW : 0 ≤ 1/H K^2 := by positivity
  have hW' : 1/H K^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (H K-1)])
  have h := finite_estimate U V (fun n => phase n) (fun n => slopeF n)
    A (K-A) Q R (1/H K^2) (epsLin K) c (pow_pos hrs _) (pow_pos hrs _) hE hc
  simp only [hB] at h
  specialize h (fun j hj hj' => by
      have hg := (hEnds j hj hj').2.2
      rw [abs_le]; constructor <;> linarith [hg.1,hg.2])
    (fun j hj hj' => by
      have hl := (log_bounds K hK hH (show (cut K:ℝ)≤j by exact_mod_cast hj) (show (j:ℝ)≤K by exact_mod_cast hj'.le)).1
      unfold slopeF
      constructor <;> apply_rules [div_nonneg, div_le_one_of_le₀] <;> nlinarith [sq_nonneg (log (j:ℝ)-1)])
    (fun i j hij hj => by
      have ht := (taylor_bounds A K c (1/(A:ℝ)) hA' hc.le hcurv (x:=(A:ℝ)+i) (y:=(A:ℝ)+j)
        (by simp) (by exact_mod_cast (show A+j ≤ K by omega)) (by exact_mod_cast (show A+i ≤ A+j by omega))).1
      push_cast
      simpa using ht)
    (fun s i hs hsi hi => by
      have hsi' : (s:ℝ)+i ≤ K := by exact_mod_cast hsi.le
      have ht := (taylor_bounds A K c (1/(A:ℝ)) hA' hc.le hcurv (x:=s) (y:=(s:ℝ)+i)
        (by exact_mod_cast hs) hsi' (by simp)).2
      have hk := hEnds (s+i) (by omega) hsi
      simp only [add_sub_cancel_left] at ht
      have h' : (1/(A:ℝ))*(i:ℝ)^2 ≤ (base K:ℝ)^28/cut K := by
        have hi' : (i:ℝ) ≤ (base K:ℝ)^14 := by exact_mod_cast hi.le
        rw [show (base K:ℝ)^28=((base K:ℝ)^14)^2 by ring,one_div,←div_eq_inv_mul]
        gcongr
      have ht' := abs_le.mp (ht.trans h')
      unfold epsLin
      have hu := abs_le.mp hk.1
      have hv := abs_le.mp hk.2.1
      push_cast at hu hv
      constructor <;> rw [abs_le] <;> constructor <;> linarith [ht'.1,ht'.2,hu.1,hu.2,hv.1,hv.2])
  have hnn : 0 ≤ 2*(epsLin K+1/(base K:ℝ)^14)+1/(base K:ℝ)^4 := by positivity
  simp only [Q,R,Nat.cast_pow,Nat.cast_sub hAK,A,c] at h
  exact h.trans (by unfold badErr; nlinarith [mul_nonneg (Nat.cast_nonneg (cut K): (0:ℝ)≤cut K) hnn])


private noncomputable def total (K : ℕ) := seg (window U V) 0 K

private lemma allBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |window U V k| ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp windowBound
  let Z := ∑ j ∈ range N, |window U V j|
  have hZ : 0 ≤ Z := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨Z+1,by linarith,?_⟩
  intro k
  by_cases hk : k < N
  · have h := Finset.single_le_sum (f:=fun j => |window U V j|) (fun _ _ => abs_nonneg _) (mem_range.mpr hk)
    linarith
  · have h := hN k (by omega)
    rw [abs_of_nonneg h.1]
    linarith [h.2]

private lemma total_asymp : Tendsto (fun K => total K*H K^2/(K:ℝ)) atTop (𝓝 1) := by
  obtain ⟨C,hC,hbound⟩ := allBound
  have hsum := ((cutSize.const_mul (C+1)).add ratErr).add smallBad
  have hlim : Tendsto (fun K => |total K*H K^2/(K:ℝ)-1|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ (by simpa using hsum)
    filter_upwards [coreEstimate,cutLT,Htop.eventually_ge_atTop 1,Xpos] with K hcore hcut hH hK
    let f (j : ℕ) := window U V j-1/H K^2
    have h1 : 1/H K^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (H K-1)])
    have h2 : |seg f 0 (cut K)| ≤ (cut K:ℝ)*(C+1) := by
      calc |seg f 0 (cut K)| ≤ ∑ j ∈ range (cut K), |f (0+j)| := Finset.abs_sum_le_sum_abs _ _
           _ ≤ ∑ _ ∈ range (cut K), (C+1) := by
             apply Finset.sum_le_sum
             intro j _
             simpa only [f,abs_of_nonneg (by positivity : 0 ≤ 1/H K^2),zero_add] using
               (abs_sub (window U V j) (1/H K^2)).trans (add_le_add (hbound j) ((abs_of_nonneg (by positivity : 0 ≤ 1/H K^2)).le.trans h1))
           _ = _ := by simp [mul_add]
    have ha : |seg f 0 K| ≤ (cut K:ℝ)*(C+1)+
        ((K:ℝ)*(2*(epsLin K+1/(base K:ℝ)^14)+1/(base K:ℝ)^4)+badErr K+(base K:ℝ)^14) := by
      conv_lhs => rw [←Nat.add_sub_of_le hcut.le]
      rw [seg_add,zero_add]
      exact (abs_add_le ..).trans (add_le_add h2 hcore)
    have heq : seg f 0 K=total K-K*(1/H K^2) := by simp [seg,f,total,Finset.sum_sub_distrib]
    have hgoal : |total K*H K^2/(K:ℝ)-1|=|seg f 0 K| * (H K)^2/K := by
      rw [show total K*H K^2/(K:ℝ)-1=(seg f 0 K)*H K^2/K by rw [heq]; field_simp]
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (H K)),abs_of_pos hK]
    rw [hgoal]
    calc _ ≤ ((cut K:ℝ)*(C+1)+
          ((K:ℝ)*(2*(epsLin K+1/(base K:ℝ)^14)+1/(base K:ℝ)^4)+badErr K+(base K:ℝ)^14))*H K^2/K := by gcongr
         _ = _ := by field_simp; ring
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)


private lemma uError : Tendsto (fun k : ℕ => U k-phase k) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsmall : Tendsto (fun k : ℕ => H k/k) atTop (𝓝 0) := by simpa using logpow_vanish 1
  have hlim := hsmall.const_mul 2
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (by simpa using hlim)
  filter_upwards [Hpos,Xpos,hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1)] with k hl hk hs
  have h := inv_exp_error (div_pos hl hk) hs.le
  simpa [U,ep,phase,H,inv_div,Real.norm_eq_abs] using h

private lemma uScale : Tendsto (fun k : ℕ => U k*H k/k) atTop (𝓝 1) := by
  have hp : Tendsto (fun k : ℕ => H k/k) atTop (𝓝 0) := by simpa using logpow_vanish 1
  have h := ((uError.sub_const (1/2:ℝ)).mul hp).const_add 1
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [Hpos,Xpos] with k hl hk
  unfold phase H at *
  field_simp
  ring

private lemma normTop (p : ℕ) : Tendsto (fun k : ℕ => (k:ℝ)/H k^p) atTop atTop := by
  have hp : Tendsto (fun k : ℕ => H k^p/k) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨logpow_vanish p,by filter_upwards [Hpos,Xpos] with k hl hk; exact div_pos (pow_pos hl _) hk⟩
  simpa [Pi.inv_def,inv_div] using hp.inv_tendsto_nhdsGT_zero

private lemma uTop : Tendsto U atTop atTop := by
  have h := uScale.pos_mul_atTop (by norm_num) (normTop 1)
  apply h.congr'
  filter_upwards [Hpos,Xpos] with k hl hk
  field_simp

private lemma spaced : ∀ᶠ k in atTop, U k < V (k+1) := by
  filter_upwards [Htop.eventually_gt_atTop 2,Xtop.eventually_gt_atTop 1] with k hl hk
  unfold U V ep
  push_cast
  have hpos : 0 < exp (log ((k:ℝ)+1+1)/(k+1))-1 := by
    rw [sub_pos,one_lt_exp_iff]
    exact div_pos (log_pos (by linarith)) (by linarith)
  apply inv_strictAnti₀ hpos
  apply sub_lt_sub_right
  apply exp_lt_exp.mpr
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hlog := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1+1)/k by positivity)
  rw [log_div (by linarith) (by linarith)] at hlog
  have h2 : (log ((k:ℝ)+1+1)-log k)*(k:ℝ) ≤ 2 := by
    rw [show (2:ℝ)=(((k:ℝ)+1+1)/k-1)*k by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hlog (by positivity)
  unfold H at hl
  linarith

private lemma slow : ∀ᶠ k in atTop, U (k+1)-U k < 1 := by
  have hs := uError.comp (tendsto_add_atTop_nat 1)
  have h := hs.sub uError
  have h' := h.add (Htop.const_div_atTop 1)
  filter_upwards [h'.eventually_lt_const (by norm_num : (0:ℝ)-0+0 < 1), Xtop.eventually_gt_atTop 1] with k ht hk
  change U (k+1)-phase (k+1:ℕ)-(U k-phase k)+1/H k < 1 at ht
  have hlog := log_le_log (show (0:ℝ)<k by linarith) (show (k:ℝ) ≤ k+1 by linarith)
  have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (k:ℝ)+1) (log_pos hk) hlog
  unfold phase at ht
  push_cast at ht
  unfold H at ht
  rw [show ((k:ℝ)+1)/log k=(k:ℝ)/log k+1/log k by ring] at h1
  linarith

private lemma peaks : ∀ᶠ k in atTop, (∀ j≤k, U j ≤ U k) ∧ (∀ j>k, U k < V j) := by
  have he : ∀ᶠ k in atTop, U k < V (k+1) ∧ V (k+1) ≤ U (k+1) := by
    filter_upwards [spaced,Xtop.eventually_gt_atTop 1] with k h hk
    exact ⟨h,ordered_end (by push_cast; linarith)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hm : Monotone (fun j => U (N+j)) := monotone_nat_of_le_succ (fun j => by
    have h := hN (N+j) (by omega)
    exact h.1.le.trans h.2)
  have mono (a b : ℕ) (ha : N≤a) (hab : a≤b) : U a ≤ U b := by
    simpa [Nat.add_sub_of_le ha,Nat.add_sub_of_le (ha.trans hab)] using hm (show a-N ≤ b-N by omega)
  let C := ∑ j ∈ range N, |U j|
  filter_upwards [eventually_ge_atTop N,uTop.eventually_ge_atTop C] with k hk hc
  constructor
  · intro j hj
    by_cases hn : N≤j
    · exact mono j k hn hj
    · exact (le_abs_self _).trans ((Finset.single_le_sum (f:=fun j => |U j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega : j < N))).trans hc)
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact (mono k j hk (by omega)).trans_lt (hN j (by omega)).1


private noncomputable def edge (k : ℕ) := ⌊U k⌋₊+1
private noncomputable abbrev num := count

private lemma edge_cast {k : ℕ} (hk : 0 ≤ U k) : (edge k:ℤ) = ⌊U k⌋+1 := by
  simp [edge,Int.natCast_floor_eq_floor hk]

private lemma edgeScale : Tendsto (fun k : ℕ => (edge k:ℝ)*H k/k) atTop (𝓝 1) := by
  have h := (tendsto_nat_floor_div_atTop (R:=ℝ)).comp uTop
  have hr : Tendsto (fun k => (edge k:ℝ)/U k) atTop (𝓝 1) := by
    simpa [edge,Function.comp_def,add_div] using h.add (uTop.const_div_atTop 1)
  apply Tendsto.congr' _ (by simpa using hr.mul uScale)
  filter_upwards [uTop.eventually_gt_atTop 0] with k hk
  field_simp

private lemma edgeTop : Tendsto edge atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_nat_floor_atTop.comp uTop)
  exact Eventually.of_forall (fun k => Nat.le_succ _)

private lemma edge_step : ∀ᶠ k in atTop, edge (k+1) ≤ edge k+1 := by
  filter_upwards [slow,uTop.eventually_gt_atTop 1,spaced,Xtop.eventually_gt_atTop 1] with k hs hu hv hk
  have hU' : 0 ≤ U (k+1) := by linarith [ordered_end (k:=k+1) (by push_cast; linarith)]
  have he := edge_cast (k:=k) (by linarith)
  have he' := edge_cast hU'
  have h : ((⌊U (k+1)⌋:ℤ):ℝ) < (⌊U k⌋:ℝ)+2 := by
    linarith [Int.lt_floor_add_one (U k),Int.floor_le (U (k+1))]
  have hp : ⌊U (k+1)⌋ < ⌊U k⌋+2 := by exact_mod_cast h
  omega

private lemma count_step : ∀ᶠ k in atTop,
    (num (edge (k+1)):ℝ)-num (edge k)=window U V (k+1) := by
  classical
  have hnext := (tendsto_add_atTop_nat 1).eventually peaks
  filter_upwards [peaks,hnext,edge_step,spaced,uTop.eventually_gt_atTop 1,
    Xtop.eventually_gt_atTop 1] with k hp hn hstep hs hu hk
  have hVU := ordered_end (k:=k+1) (by push_cast; linarith)
  have hs1 := Int.floor_mono hs.le
  have hs2 := Int.floor_mono hVU
  have he := edge_cast (k:=k) (by linarith)
  have he' := edge_cast (k:=k+1) (by linarith)
  have hle : edge k ≤ edge (k+1) := by omega
  rcases hle.eq_or_lt with h | h
  · rw [←h,sub_self]
    unfold window
    have hh : ⌊U (k+1)⌋=⌊V (k+1)⌋ := by omega
    rw [hh,sub_self]
  · have hh : edge (k+1) = edge k+1 := by omega
    have hFU : ⌊U (k+1)⌋=(edge k:ℤ) := by omega
    have hu' : U k < (edge k:ℝ) := by
      have h' : ((edge k):ℝ) = (⌊U k⌋:ℝ)+1 := by exact_mod_cast he
      linarith [Int.lt_floor_add_one (U k)]
    have hu'' : (edge k:ℝ) ≤ U (k+1) := by
      have h' : (⌊U (k+1)⌋:ℝ) = (edge k:ℝ) := by exact_mod_cast hFU
      linarith [Int.floor_le (U (k+1))]
    have hgood : good (edge k) ↔ V (k+1)<(edge k:ℝ) := by
      have hpos : 0 < edge k := Nat.succ_pos _
      constructor
      · rintro ⟨_,j,hj,hpow⟩
        obtain ⟨hlo,hhi⟩ := (pow_window_iff hpos hj).mp hpow
        by_cases hj' : j≤k
        · linarith [hp.1 j hj']
        by_cases hj'' : k+1<j
        · linarith [hn.2 j hj'']
        rwa [show j=k+1 by omega] at hlo
      · intro hv
        have hi : 1 < k+1 := by exact_mod_cast (show (1:ℝ)<(k:ℝ)+1 by linarith)
        exact ⟨hpos,k+1,hi,(pow_window_iff hpos hi).mpr ⟨hv,hu''⟩⟩
    rw [hh]
    unfold num count
    rw [Nat.count_succ]
    by_cases hg : good (edge k)
    · have ht := hgood.mp hg
      have hlow : ⌊V (k+1)⌋ < (edge k:ℤ) := Int.floor_lt.mpr (by simpa using ht)
      have hh' : ⌊V (k+1)⌋+1=⌊U (k+1)⌋ := by omega
      rw [if_pos hg]
      unfold window
      push_cast
      exact_mod_cast (show (Nat.count good (edge k):ℤ)+1-Nat.count good (edge k) = ⌊U (k+1)⌋-⌊V (k+1)⌋ by omega)
    · have ht := le_of_not_gt (fun h => hg (hgood.mpr h))
      have hlow : (edge k:ℤ) ≤ ⌊V (k+1)⌋ := Int.le_floor.mpr (by simpa using ht)
      have hh' : ⌊U (k+1)⌋=⌊V (k+1)⌋ := by omega
      simp [hg,window,hh']

private lemma counted_asymp :
    Tendsto (fun k : ℕ => ((num (edge k):ℝ)+1)*H k^2/k) atTop (𝓝 1) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp count_step
  have hT (k : ℕ) : total (k+1)=total k+window U V k := by simp [total,seg,sum_range_succ]
  let C := (num (edge N):ℝ)-total (N+1)
  have hconst (k : ℕ) (hk : N≤k) : (num (edge k):ℝ)-total (k+1)=C := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => linarith [hN k hk,hT (k+1)]
  have hsmall : Tendsto (fun k => window U V k*(H k^2/k)) atTop (𝓝 0) :=
    bdd_le_mul_tendsto_zero (windowBound.mono fun _ h => h.1) (windowBound.mono fun _ h => h.2) (logpow_vanish 2)
  have ht := (total_asymp.add hsmall).add ((logpow_vanish 2).const_mul (C+1))
  apply Tendsto.congr' _ (by simpa using ht)
  filter_upwards [eventually_ge_atTop N,Xpos] with k hk hpos
  have h := hconst k hk
  rw [hT] at h
  field_simp
  linear_combination (H k)^2*(-h)


private noncomputable def rankEdge (k : ℕ) : ℝ := (num (edge k):ℝ)+1

private lemma rankTop : Tendsto rankEdge atTop atTop := by
  have h := counted_asymp.pos_mul_atTop (by norm_num) (normTop 2)
  apply h.congr'
  filter_upwards [Hpos,Xpos] with k hH hk
  unfold rankEdge
  field_simp

private lemma rankLog : Tendsto (fun k => log (rankEdge k)/H k) atTop (𝓝 1) := by
  have hh := Real.continuousAt_log (by norm_num : (1:ℝ)≠0)
  have hg : Tendsto (fun k : ℕ => log (rankEdge k*H k^2/k)) atTop (𝓝 0) := by
    simpa [rankEdge,Function.comp_def] using hh.tendsto.comp counted_asymp
  have h1 := hg.div_atTop Htop
  have h2 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Htop
  have h := (h1.const_add 1).sub (h2.const_mul 2)
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [Xpos,Hpos,rankTop.eventually_gt_atTop 0] with k hk hH hr
  change 1+log (rankEdge k*H k^2/k)/H k-2*(log (H k)/H k)=_
  rw [log_div (by positivity) hk.ne',log_mul hr.ne' (pow_ne_zero _ hH.ne'),log_pow]
  change 1+(log (rankEdge k)+2*log (H k)-H k)/H k-2*(log (H k)/H k)=_
  field_simp
  ring

private lemma sampleRatio : Tendsto (fun k => (edge k:ℝ)/(rankEdge k*log (rankEdge k))) atTop (𝓝 1) := by
  have h := (edgeScale.div counted_asymp (by norm_num)).div rankLog (by norm_num)
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [Xpos,Hpos,rankTop.eventually_gt_atTop 1] with k hk hl hr
  change ((edge k:ℝ)*H k/k)/(rankEdge k*H k^2/k)/(log (rankEdge k)/H k)=_
  have hlog := log_pos hr
  field_simp

private lemma infiniteGood : Set.Infinite {m | good m} := by
  classical
  intro hf
  have h := rankTop.eventually_gt_atTop ((hf.toFinset.card:ℝ)+1)
  have h' := h.exists
  obtain ⟨k,hk⟩ := h'
  have hbound : num (edge k) ≤ hf.toFinset.card := Nat.count_le_card hf _
  have hbound' : (num (edge k):ℝ) ≤ hf.toFinset.card := by exact_mod_cast hbound
  unfold rankEdge at hk
  linarith

private lemma edge_reaches (m : ℕ) : ∃ k, m ≤ edge k := (edgeTop.eventually_ge_atTop m).exists
private noncomputable def pre (m : ℕ) := Nat.find (edge_reaches m)

private lemma preTop : Tendsto pre atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  let b := ∑ k ∈ range N, edge k
  filter_upwards [eventually_gt_atTop b] with m hm
  have hpre : m ≤ edge (pre m) := Nat.find_spec (edge_reaches _)
  by_contra! hbad
  have hle : edge (pre m) ≤ b := Finset.single_le_sum (f:=edge) (fun _ _ => Nat.zero_le _) (mem_range.mpr hbad)
  omega

private lemma pre_exact : ∀ᶠ m in atTop, edge (pre m)=m := by
  have ht := (tendsto_sub_atTop_nat 1).comp preTop
  filter_upwards [preTop.eventually_ge_atTop 1,ht.eventually edge_step] with m hpos h
  have hsucc : pre m-1+1=pre m := by omega
  have hpre : m ≤ edge (pre m) := Nat.find_spec (edge_reaches _)
  have hp : ¬m ≤ edge (pre m-1) := Nat.find_min (edge_reaches m) (show pre m-1 < pre m by omega)
  change edge (pre m-1+1) ≤ edge (pre m-1)+1 at h
  rw [hsucc] at h
  omega

private lemma countLimit : Tendsto (fun M : ℕ => (count M:ℝ)*log M/M) atTop (𝓝 1) := by
  have hlog : Tendsto (fun k => log (edge k)/H k) atTop (𝓝 1) := by
    have hz : Tendsto (fun k => log ((edge k:ℝ)*H k/k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp edgeScale
    have hg := ((hz.div_atTop Htop).const_add 1).sub (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Htop)
    apply Tendsto.congr' _ (by simpa using hg)
    filter_upwards [Hpos,Xpos,edgeTop.eventually_gt_atTop 0] with k hl hk he
    have he' : (0:ℝ) < edge k := by exact_mod_cast he
    change 1+log ((edge k:ℝ)*H k/k)/H k-log (H k)/H k=_
    rw [log_div (by positivity) hk.ne',log_mul he'.ne' hl.ne']
    change 1+(log (edge k)+log (H k)-H k)/H k-log (H k)/H k=_
    field_simp
    ring
  have hsmall : Tendsto (fun k => log (edge k)/(edge k:ℝ)) atTop (𝓝 0) := by
    simpa [H,Function.comp_def] using (logpow_vanish 1).comp edgeTop
  have h := ((counted_asymp.div edgeScale (by norm_num)).mul hlog).sub hsmall
  have hsample : Tendsto (fun k => (count (edge k):ℝ)*log (edge k)/(edge k:ℝ)) atTop (𝓝 1) := by
    apply Tendsto.congr' _ (by simpa using h)
    filter_upwards [Xpos,Hpos,edgeTop.eventually_gt_atTop 0] with k hk hl he
    have he' : (0:ℝ) < edge k := by exact_mod_cast he
    dsimp only [num]
    field_simp
    ring
  apply (hsample.comp preTop).congr'
  filter_upwards [pre_exact] with m hm
  simp [hm]

theorem solved : Statement := by
  classical
  have hf : (Set.ofPred good).Infinite := infiniteGood
  have ha : Tendsto a atTop atTop := (Nat.nth_strictMono hf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  refine ⟨infiniteGood,countLimit,?_⟩
  have h := sampleRatio.comp (preTop.comp ha)
  apply h.congr'
  filter_upwards [ha.eventually pre_exact,eventually_ge_atTop 1] with n hn h1
  change (edge (pre (a n)):ℝ)/(rankEdge (pre (a n))*log (rankEdge (pre (a n))))=_
  unfold rankEdge
  rw [hn]
  have hcount : num (a n) = n-1 := Nat.count_nth_of_infinite hf _
  rw [hcount,Nat.cast_sub h1,Nat.cast_one,sub_add_cancel]


end OMA.S_oeis_a066661

open OMA.S_oeis_a066661 in
theorem OMA.solution : type_of% @OMA.S_oeis_a066661.main := solved
