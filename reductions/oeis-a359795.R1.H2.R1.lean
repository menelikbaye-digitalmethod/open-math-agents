import OMAReductions.R_oeis_a359795_R1

/-!
# Restrictions on odd cross-family collisions in A359795

The two weighted sums have the same least index in a collision. Modulo three,
the parameter-three sum is one and the parameter-one sum is
`1 + x + x^2 - |S|`, where `x = ∑ i ∈ S, 2^(i+1)`.
This excludes `|S| ≡ 1 (mod 3)`. Positivity excludes a singleton right set
and either containment of the two sets. If both sets have three elements,
the highest-degree terms and the shared least index bound the required ratio
of their dyadic products strictly between eight and sixteen.
-/

-- Credit: @jknollm

/-! Congruence obstructions for cross-family collisions in A359795. -/
namespace OMA.SubsetsOddCollision

private def weighted (b : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

@[simp] theorem weighted_empty (b : ℕ) : weighted b ∅ = 1 := by simp [weighted]

theorem weighted_insert (b i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
    weighted b (insert i S) = weighted b S + b*2^(i+1)*weighted (b+1) S := by
  unfold weighted
  rw [Finset.sum_powerset_insert hi]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hi' : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
  rw [Finset.card_insert_of_notMem hi', Finset.prod_insert hi',
    Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
  ring

private def digitSum (S : Finset ℕ) : ZMod 3 :=
  ∑ i ∈ S, 2^(i+1)

theorem weighted_three_mod (S : Finset ℕ) : (weighted 3 S : ZMod 3) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp [weighted_insert 3 i S hi, ih, show (3:ZMod 3)=0 by decide]

private theorem weighted_two_mod (S : Finset ℕ) :
    (weighted 2 S : ZMod 3) = 1 + 2*digitSum S := by
  induction S using Finset.induction_on with
  | empty => simp [digitSum]
  | @insert i S hi ih =>
    simp only [weighted_insert 2 i S hi, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ih, show (2:ℕ)+1=3 by decide, weighted_three_mod, mul_one, digitSum, Finset.sum_insert hi]
    ring

theorem weighted_one_mod (S : Finset ℕ) :
    (weighted 1 S : ZMod 3) = 1 + digitSum S + digitSum S^2 - (S.card:ZMod 3) := by
  induction S using Finset.induction_on with
  | empty => simp [digitSum]
  | @insert i S hi ih =>
    have hx : ((2:ZMod 3)^(i+1))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm (i+1) 2, pow_mul, show (2:ZMod 3)^2=1 by decide, one_pow]
    simp only [weighted_insert 1 i S hi, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ih, show (1:ℕ)+1=2 by decide, weighted_two_mod, digitSum, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_one]
    linear_combination -hx

theorem no_collision_of_card_one_mod_three {S T : Finset ℕ} (hs : S.card % 3 = 1) :
    weighted 1 S ≠ weighted 3 T := by
  intro h
  have hc : (S.card:ZMod 3) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff' S.card 1 3).mpr
    exact hs
  have hd := congrArg (fun n : ℕ => (n:ZMod 3)) h
  rw [weighted_three_mod, weighted_one_mod, hc] at hd
  have hf : ∀ s : ZMod 3, 1+s+s^2-1 ≠ 1 := by decide
  exact hf _ hd

theorem weighted_mod_one (b k : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, k ≤ i) :
    weighted b S ≡ 1 [MOD 2^(k+1)] := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp only [weighted_empty]; rfl
  | @insert i S hi ih =>
    rw [weighted_insert b i S hi]
    have hki := h i (Finset.mem_insert_self _ _)
    have hd : 2^(k+1) ∣ b*2^(i+1)*weighted (b+1) S :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _) _
    have hh := ih b (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [add_zero] using hh.add (Nat.modEq_zero_iff_dvd.mpr hd)

theorem modulo_at_least_index (b s : ℕ) (S : Finset ℕ) (hs : s ∈ S)
    (hmin : ∀ j ∈ S, s ≤ j) :
    weighted b S ≡ 1 + b*2^(s+1) [MOD 2^(s+2)] := by
  have hlarge (j : ℕ) (hj : j ∈ S.erase s) : s+1 ≤ j := by
    have hne := (Finset.mem_erase.mp hj).1
    have hle := hmin j (Finset.mem_of_mem_erase hj)
    omega
  have hErase := weighted_insert b s (S.erase s) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hs] at hErase
  rw [hErase]
  have h1 := weighted_mod_one b (s+1) (S.erase s) hlarge
  have h2 := weighted_mod_one (b+1) (s+1) (S.erase s) hlarge
  simpa only [mul_one] using h1.add (h2.mul_left (b*2^(s+1)))

private theorem not_modulo_one_at_least_index (b s : ℕ) (hb : Odd b) (S : Finset ℕ)
    (hs : s ∈ S) (hmin : ∀ j ∈ S, s ≤ j) :
    ¬ weighted b S ≡ 1 [MOD 2^(s+2)] := by
  intro h
  have hh := (modulo_at_least_index b s S hs hmin).symm.trans h
  have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (c := 1)
    (show 1+b*2^(s+1) ≡ 1+0 [MOD 2^(s+2)] by simpa using hh))
  rw [show s+2=(s+1)+1 by omega, pow_succ, mul_comm b, Nat.mul_dvd_mul_iff_left (by positivity)] at hd
  exact hb.not_two_dvd_nat hd

theorem least_index_agrees (S T : Finset ℕ) (hS : S.Nonempty) (hT : T.Nonempty)
    (he : weighted 1 S = weighted 3 T) : S.min' hS = T.min' hT := by
  rcases lt_trichotomy (S.min' hS) (T.min' hT) with h | h | h
  · have ht := weighted_mod_one 3 (S.min' hS+1) T (fun j hj =>
      Nat.succ_le_of_lt (h.trans_le (Finset.min'_le T j hj)))
    exact False.elim (not_modulo_one_at_least_index 1 _ (by decide) S
      (Finset.min'_mem S hS) (Finset.min'_le S) (he.symm ▸ ht))
  · exact h
  · have hs := weighted_mod_one 1 (T.min' hT+1) S (fun j hj =>
      Nat.succ_le_of_lt (h.trans_le (Finset.min'_le S j hj)))
    exact False.elim (not_modulo_one_at_least_index 3 _ (by decide) T
      (Finset.min'_mem T hT) (Finset.min'_le T) (he ▸ hs))

theorem weighted_mono (b : ℕ) {S T : Finset ℕ} (h : S ⊆ T) : weighted b S ≤ weighted b T := by
  unfold weighted
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr h) (fun _ _ _ => Nat.zero_le _)

theorem no_collision_right_singleton (S : Finset ℕ) (hS : S.Nonempty) (t : ℕ) :
    weighted 1 S ≠ weighted 3 {t} := by
  intro hEq
  have hmin := least_index_agrees S {t} hS (Finset.singleton_nonempty t) hEq
  rw [Finset.min'_singleton] at hmin
  have ht : t ∈ S := hmin ▸ Finset.min'_mem S hS
  by_cases hS1 : S = {t}
  · exact no_collision_of_card_one_mod_three (by simp [hS1]) hEq
  have hS2 : ∃ j ∈ S, j ≠ t := by
    by_contra! hh
    exact hS1 (Finset.Subset.antisymm (fun j hj => Finset.mem_singleton.mpr (hh j hj))
      (Finset.singleton_subset_iff.mpr ht))
  obtain ⟨j,hj,hjt⟩ := hS2
  have hlt : t < j := lt_of_le_of_ne (hmin ▸ Finset.min'_le S j hj) hjt.symm
  have hbound : weighted 1 ({t,j}:Finset ℕ) ≤ weighted 1 S :=
    weighted_mono 1 (by simp [Finset.insert_subset_iff, ht, hj])
  have hj2 : 2^(t+2) ≤ 2^(j+1) := pow_le_pow_right' (by decide : (1:ℕ)≤2) (by omega)
  have hstrict : weighted 3 {t} < weighted 1 ({t,j}:Finset ℕ) := by
    rw [show ({t}:Finset ℕ)=insert t ∅ by simp, weighted_insert _ _ _ (by simp),
      weighted_insert 1 t {j} (by simpa using hjt.symm),
      show ({j}:Finset ℕ)=insert j ∅ by simp]
    simp only [weighted_insert _ _ _ (by simp : j ∉ (∅:Finset ℕ)), weighted_empty, mul_one, one_mul]
    rw [pow_succ] at hj2
    have hp : 0 < (2:ℕ)^(t+1)*2^(j+1) := by positivity
    nlinarith
  exact (not_lt_of_ge hbound) (hEq.symm ▸ hstrict)

private theorem ascFactorial_param_mono {b c : ℕ} (h : b ≤ c) (k : ℕ) :
    b.ascFactorial k ≤ c.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem weighted_one_lt_three (S : Finset ℕ) (hs : S.Nonempty) :
    weighted 1 S < weighted 3 S := by
  unfold weighted
  apply Finset.sum_lt_sum
  · intro I _
    exact Nat.mul_le_mul_right _ (ascFactorial_param_mono (by decide) I.card)
  · obtain ⟨i,hi⟩ := hs
    refine ⟨{i}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi), ?_⟩
    simp only [Finset.card_singleton, Finset.prod_singleton, Nat.ascFactorial_succ,
      Nat.ascFactorial_zero, Nat.add_zero, mul_one, one_mul]
    have hpos : 0 < (2:ℕ)^(i+1) := by positivity
    omega

theorem no_collision_of_left_subset {S T : Finset ℕ} (hS : S.Nonempty) (h : S ⊆ T) :
    weighted 1 S ≠ weighted 3 T :=
  ((weighted_one_lt_three S hS).trans_le (weighted_mono 3 h)).ne

theorem no_collision_of_right_subset_same_parity {S T : Finset ℕ}
    (ht : T.Nonempty) (hS : Odd S.card) (hT : Odd T.card) (h : T ⊆ S) :
    weighted 1 S ≠ weighted 3 T := by
  by_cases he : S = T
  · rw [he]
    exact (weighted_one_lt_three T ht).ne
  have hlt : T.card < S.card := by
    apply Nat.lt_of_not_ge
    intro hc
    exact he (Finset.eq_of_subset_of_card_le h hc).symm
  have hg : 1 < (S \ T).card := by
    rw [Finset.card_sdiff_of_subset h]
    have hs := Nat.odd_iff.mp hS
    have ht' := Nat.odd_iff.mp hT
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hg
  have ⟨his,hit⟩ := Finset.mem_sdiff.mp hi
  have ⟨hjs,hjt⟩ := Finset.mem_sdiff.mp hj
  have hir : i ∉ insert j T := by simp [hij,hit]
  have hsub : insert i (insert j T) ⊆ S := by simp [Finset.insert_subset_iff, his,hjs,h]
  have hbase : 1 ≤ weighted 3 T := by
    simpa using (weighted_mono 3 (Finset.empty_subset T))
  have hp (k : ℕ) : 1 ≤ (2:ℕ)^(k+1) := Nat.one_le_pow _ _ (by decide)
  have hbelow : weighted 3 T < 2^(i+1)*(2*2^(j+1)*weighted 3 T) := by
    calc
      weighted 3 T < 2*weighted 3 T := by omega
      _ = 1*(2*1*weighted 3 T) := by ring
      _ ≤ _ := by gcongr <;> exact hp _
  have hh : weighted 3 T < weighted 1 (insert i (insert j T)) := by
    refine hbelow.trans_le ?_
    rw [weighted_insert 1 i (insert j T) hir, show (1:ℕ)+1=2 by decide,
      weighted_insert 2 j T hjt, show (2:ℕ)+1=3 by decide, one_mul]
    apply (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans
    exact Nat.le_add_left _ _
  exact ((hh.trans_le (weighted_mono 1 hsub)).ne).symm


end OMA.SubsetsOddCollision


/-! The two weighted subset sums cannot collide when both sets have three elements. -/
namespace OMA.SubsetsOddCollision

private def lowerTerms (x y z : ℝ) : ℝ := 1+x+y+z+2*(x*y+x*z+y*z)

private theorem lowerTerms_lt_two_mul {x y z : ℝ} (hx : 2 ≤ x) (hy : 4 ≤ y) (hz : 8 ≤ z) :
    lowerTerms x y z < 2*(x*y*z) := by
  let P := x*y*z
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hxy : 8 ≤ x*y := by
    calc
      (8:ℝ) = 2*4 := by norm_num
      _ ≤ _ := mul_le_mul hx hy (by norm_num) hx0
  have hxz : 16 ≤ x*z := by
    calc
      (16:ℝ) = 2*8 := by norm_num
      _ ≤ _ := mul_le_mul hx hz (by norm_num) hx0
  have hyz : 32 ≤ y*z := by
    calc
      (32:ℝ) = 4*8 := by norm_num
      _ ≤ _ := mul_le_mul hy hz (by norm_num) hy0
  have hP : 64 ≤ P := by
    calc
      (64:ℝ) = 8*8 := by norm_num
      _ ≤ _ := mul_le_mul hxy hz (by norm_num) (by positivity)
  have hX : 32*x ≤ P := by
    dsimp [P]
    nlinarith only [mul_le_mul_of_nonneg_left hyz hx0]
  have hY : 16*y ≤ P := by
    dsimp [P]
    nlinarith only [mul_le_mul_of_nonneg_left hxz hy0]
  have hZ : 8*z ≤ P := by
    dsimp [P]
    nlinarith only [mul_le_mul_of_nonneg_left hxy hz0]
  have hXY : 8*(x*y) ≤ P := by
    dsimp [P]
    nlinarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ x*y by positivity)]
  have hXZ : 4*(x*z) ≤ P := by
    dsimp [P]
    nlinarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ x*z by positivity)]
  have hYZ : 2*(y*z) ≤ P := by
    dsimp [P]
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ y*z by positivity)]
  change lowerTerms x y z < 2*P
  unfold lowerTerms
  nlinarith only [hP,hX,hY,hZ,hXY,hXZ,hYZ]

private theorem lowerTerms_lt_mul {x y z : ℝ} (hx : 4 ≤ x) (hy : 8 ≤ y) (hz : 16 ≤ z) :
    lowerTerms x y z < x*y*z := by
  have h := lowerTerms_lt_two_mul (show 2 ≤ x/2 by linarith)
    (show 4 ≤ y/2 by linarith) (show 8 ≤ z/2 by linarith)
  have hsum : 0 ≤ x+y+z := by linarith
  unfold lowerTerms at *
  nlinarith only [h,hsum]

private theorem weighted_triple (d : ℕ) {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    weighted d {a,b,c} =
      1+d*(2^(a+1)+2^(b+1)+2^(c+1))+
        d*(d+1)*(2^(a+1)*2^(b+1)+2^(a+1)*2^(c+1)+2^(b+1)*2^(c+1))+
        d*(d+1)*(d+2)*2^(a+1)*2^(b+1)*2^(c+1) := by
  have hac : a ≠ c := (hab.trans hbc).ne
  have ham : a ∉ insert b (insert c (∅ : Finset ℕ)) := by simp [hab.ne,hac]
  have hbm : b ∉ insert c (∅ : Finset ℕ) := by simp [hbc.ne]
  change weighted d (insert a (insert b (insert c ∅))) = _
  rw [weighted_insert d a _ ham, weighted_insert d b _ hbm, weighted_insert (d+1) b _ hbm]
  simp only [weighted_insert _ c _ (by simp : c ∉ (∅:Finset ℕ)), weighted_empty, mul_one]
  ring

private theorem weighted_triple_one {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    (weighted 1 {a,b,c}:ℝ) =
      lowerTerms (2^(a+1)) (2^(b+1)) (2^(c+1)) + 6*2^(a+1)*2^(b+1)*2^(c+1) := by
  rw [weighted_triple 1 hab hbc]
  push_cast
  unfold lowerTerms
  ring

private theorem weighted_triple_three {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    (weighted 3 {a,b,c}:ℝ) =
      1+3*(2^(a+1)+2^(b+1)+2^(c+1))+
        12*(2^(a+1)*2^(b+1)+2^(a+1)*2^(c+1)+2^(b+1)*2^(c+1))+
        60*2^(a+1)*2^(b+1)*2^(c+1) := by
  rw [weighted_triple 3 hab hbc]
  push_cast
  ring

private theorem triple_min {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ({a,b,c}:Finset ℕ).min' (by simp) = a := by
  apply le_antisymm (Finset.min'_le _ _ (by simp))
  apply Finset.le_min'
  intro x hx
  rcases (show x=a ∨ x=b ∨ x=c by simpa using hx) with rfl | rfl | rfl
  · rfl
  · exact hab.le
  · exact (hab.trans hbc).le

theorem no_collision_of_three_each {a b c u v w : ℕ} (hab : a < b) (hbc : b < c)
    (huv : u < v) (hvw : v < w) :
    weighted 1 {a,b,c} ≠ weighted 3 {u,v,w} := by
  intro H
  have hmin := least_index_agrees _ _ (by simp) (by simp) H
  rw [triple_min hab hbc, triple_min huv hvw] at hmin
  subst u
  let x : ℝ := 2^(a+1)
  let y : ℝ := 2^(b+1)
  let z : ℝ := 2^(c+1)
  let y' : ℝ := 2^(v+1)
  let z' : ℝ := 2^(w+1)
  let sa := (a+1)+(b+1)+(c+1)
  let sb := (a+1)+(v+1)+(w+1)
  let P : ℝ := 2^sa
  let Q : ℝ := 2^sb
  have hp : x*y*z = P := by simp [x,y,z,P,sa,pow_add]
  have hq : x*y'*z' = Q := by simp [x,y',z',Q,sb,pow_add]
  have hX : 2 ≤ x := by
    simpa [x] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤a+1 by omega))
  have hY : 4 ≤ y := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 2≤b+1 by omega))
  have hZ : 8 ≤ z := by
    simpa only [show (2:ℝ)^3=8 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 3≤c+1 by omega))
  have hY' : 4 ≤ y' := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 2≤v+1 by omega))
  have hZ' : 8 ≤ z' := by
    simpa only [show (2:ℝ)^3=8 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 3≤w+1 by omega))
  have hH := congrArg (fun n : ℕ => (n:ℝ)) H
  rw [weighted_triple_one hab hbc, weighted_triple_three huv hvw] at hH
  change lowerTerms x y z + 6*x*y*z =
    1+3*(x+y'+z')+12*(x*y'+x*z'+y'*z')+60*x*y'*z' at hH
  have hAH : lowerTerms x y z + 6*x*y*z < 8*P := by
    nlinarith only [lowerTerms_lt_two_mul hX hY hZ,hp]
  have hBlow : 60*Q ≤ 1+3*(x+y'+z')+12*(x*y'+x*z'+y'*z')+60*x*y'*z' := by
    have hQ := hq
    rw [← hQ]
    have h0 : 0 ≤ 1+3*(x+y'+z')+12*(x*y'+x*z'+y'*z') := by dsimp [x,y',z']; positivity
    nlinarith only [h0]
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  by_cases hs : sa ≤ sb+3
  · have hPQ : P ≤ 8*Q := by
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hs
      simpa only [P,Q,pow_add,show (2:ℝ)^3=8 by norm_num,mul_comm] using h
    by_cases ha : a = 0
    · have hxa : x = 2 := by simp [x,ha]
      have hBlower : 66*Q ≤ 1+3*(x+y'+z')+12*(x*y'+x*z'+y'*z')+60*x*y'*z' := by
        have h0 : 0 ≤ 1+3*(x+y'+z')+12*(x*y'+x*z') := by dsimp [x,y',z']; positivity
        rw [hxa] at h0 hq ⊢
        nlinarith only [h0,hq]
      linarith only [hAH,hPQ,hBlower,hH,hQpos]
    · have hX' : 4 ≤ x := by
        simpa only [show (2:ℝ)^2=4 by norm_num] using
          (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 2≤a+1 by omega))
      have hY2 : 8 ≤ y := by
        simpa only [show (2:ℝ)^3=8 by norm_num] using
          (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 3≤b+1 by omega))
      have hZ2 : 16 ≤ z := by
        simpa only [show (2:ℝ)^4=16 by norm_num] using
          (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 4≤c+1 by omega))
      have hA : lowerTerms x y z + 6*x*y*z < 7*P := by
        nlinarith only [lowerTerms_lt_mul hX' hY2 hZ2,hp]
      linarith only [hA,hPQ,hBlow,hH,hQpos]
  · have hPQ : 16*Q ≤ P := by
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show sb+4 ≤ sa by omega)
      simpa only [P,Q,pow_add,show (2:ℝ)^4=16 by norm_num,mul_comm] using h
    have hA : 6*P ≤ lowerTerms x y z + 6*x*y*z := by
      rw [← hp]
      have h0 : 0 ≤ lowerTerms x y z := by dsimp [lowerTerms,x,y,z]; positivity
      nlinarith only [h0]
    have hB : 1+3*(x+y'+z')+12*(x*y'+x*z'+y'*z')+60*x*y'*z' < 72*Q := by
      have h := lowerTerms_lt_two_mul hX hY' hZ'
      have h0 : 0 ≤ x+y'+z' := by dsimp [x,y',z']; positivity
      unfold lowerTerms at h
      nlinarith only [h,h0,hq]
    linarith only [hA,hPQ,hB,hH,hQpos]

private theorem sorted_triple (S : Finset ℕ) (hs : S.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ S = {a,b,c} := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hS
  let T := S.erase a
  have ha : a ∈ S := Finset.min'_mem S hS
  have hT2 : T.card = 2 := by rw [Finset.card_erase_of_mem ha, hs]
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  let b := T.min' hT
  let U := T.erase b
  have hb : b ∈ T := Finset.min'_mem T hT
  have hU1 : U.card = 1 := by rw [Finset.card_erase_of_mem hb, hT2]
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hU1
  have hcm : c ∈ U := by simp [hc]
  have hab : a < b := Finset.min'_lt_of_mem_erase_min' S hS hb
  have hbc : b < c := Finset.min'_lt_of_mem_erase_min' T hT hcm
  refine ⟨a,b,c,hab,hbc,?_⟩
  have ht : insert a T = S := Finset.insert_erase ha
  have hu : insert b U = T := Finset.insert_erase hb
  rw [hc] at hu
  rw [← hu] at ht
  exact ht.symm

theorem no_collision_of_card_three_each {S T : Finset ℕ} (hS : S.card = 3) (hT : T.card = 3) :
    weighted 1 S ≠ weighted 3 T := by
  obtain ⟨a,b,c,hab,hbc,rfl⟩ := sorted_triple S hS
  obtain ⟨u,v,w,huv,hvw,rfl⟩ := sorted_triple T hT
  exact no_collision_of_three_each hab hbc huv hvw


end OMA.SubsetsOddCollision

namespace OMA.R_oeis_a359795_R1_H2_R1

open OMA.SubsetsOddCollision

/-- Necessary conditions on the two sets in a cross-family collision. -/
private def Candidate (S T : Finset ℕ) : Prop :=
  Odd S.card ∧ Odd T.card ∧ 3 ≤ S.card ∧ 3 ≤ T.card ∧ S.card % 3 ≠ 1 ∧
  (¬ S ⊆ T) ∧ (¬ T ⊆ S) ∧
  ∃ a ∈ S, a ∈ T ∧ (∀ j ∈ S, a ≤ j) ∧ (∀ j ∈ T, a ≤ j)

/-- Equal cardinalities at least five. -/
def H1 : Prop :=
  ∀ S T : Finset ℕ, Candidate S T → S.card = T.card → 5 ≤ S.card →
    weighted 1 S ≠ weighted 3 T

/-- The right set has larger cardinality. -/
def H2 : Prop :=
  ∀ S T : Finset ℕ, Candidate S T → S.card < T.card →
    weighted 1 S ≠ weighted 3 T

/-- The left set has larger cardinality. -/
def H3 : Prop :=
  ∀ S T : Finset ℕ, Candidate S T → T.card < S.card →
    weighted 1 S ≠ weighted 3 T

theorem main : H1 → H2 → H3 → OMA.R_oeis_a359795_R1.H2 := by
  intro hSame hMoreRight hMoreLeft S T hs ht h
  have he : weighted 1 S = weighted 3 T := by
    simpa only [weighted, Nat.one_ascFactorial] using h
  have hs' := Nat.odd_iff.mp hs
  have ht' := Nat.odd_iff.mp ht
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  have hMod : S.card % 3 ≠ 1 := fun hc => no_collision_of_card_one_mod_three hc he
  have hS3 : 3 ≤ S.card := by omega
  have hT3 : 3 ≤ T.card := by
    by_contra! hlt
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
    rw [hi] at he
    exact no_collision_right_singleton S hS i he
  have hmin := least_index_agrees S T hS hT he
  have hCand : Candidate S T :=
    ⟨hs,ht,hS3,hT3,hMod,fun hc => no_collision_of_left_subset hS hc he,
      fun hc => no_collision_of_right_subset_same_parity hT hs ht hc he,
      ⟨S.min' hS,Finset.min'_mem S hS,hmin.symm ▸ Finset.min'_mem T hT,
        Finset.min'_le S,fun j hj => hmin.symm ▸ Finset.min'_le T j hj⟩⟩
  rcases lt_trichotomy S.card T.card with hlt | heq | hgt
  · exact hMoreRight S T hCand hlt he
  · by_cases h3 : S.card = 3
    · exact no_collision_of_card_three_each h3 (heq.symm.trans h3) he
    · exact hSame S T hCand heq (by omega) he
  · exact hMoreLeft S T hCand hgt he

end OMA.R_oeis_a359795_R1_H2_R1
