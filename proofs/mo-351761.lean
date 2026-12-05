import OMAStatements.S_mo_351761
-- Credit: @RGerhardt-Pressmind
open Real OMA.S_mo_351761

set_option maxHeartbeats 800000 in
private theorem sphericalMin (c s a b A B δ : ℝ) (_hcs : c^2+s^2=1)
    (hs : 0<s) (hδ : 0≤δ) :
    let v := (b-c*a)/s
    let w := (B-c*A)/s
    a^2+v^2≤1 → A^2+w^2≤1 →
    let m := maximumDot a v A w
    IsLeast (comparisons c s a b A B) (arccos m) ∧
      (arccos m ≤ δ ↔ π ≤ δ ∨ cos δ ≤ m) := by
  dsimp only
  intro ha hA
  let v := (b-c*a)/s
  let w := (B-c*A)/s
  let h := height a v
  let H := height A w
  have hv : s*v=b-c*a := by dsimp [v]; field_simp
  have hw : s*w=B-c*A := by dsimp [w]; field_simp
  have hsq : h^2=1-a^2-v^2 := Real.sq_sqrt (by dsimp [v]; linarith)
  have Hsq : H^2=1-A^2-w^2 := Real.sq_sqrt (by dsimp [w]; linarith)
  have hpos : 0≤h := Real.sqrt_nonneg _
  have Hpos : 0≤H := Real.sqrt_nonneg _
  change IsLeast _ (arccos (a*A+v*w+h*H)) ∧
    (arccos (a*A+v*w+h*H) ≤ δ ↔ π ≤ δ ∨ cos δ ≤ a*A+v*w+h*H)
  have l : -1 ≤ a*A+v*w+h*H := by
    nlinarith [sq_nonneg (a+A),sq_nonneg (v+w),sq_nonneg (h+H)]
  have u : a*A+v*w+h*H ≤ 1 := by
    nlinarith [sq_nonneg (a-A),sq_nonneg (v-w),sq_nonneg (h-H)]
  constructor
  · constructor
    · refine ⟨![a,v,h], ![A,w,H], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [sphere,dot] <;> nlinarith
    · rintro d ⟨p,q,hp,hq,hpa,hpb,hqA,hqB,rfl⟩
      have pv : p 1=v := by
        apply mul_left_cancel₀ hs.ne'
        rw [hpa] at hpb
        linarith only [hpb,hv]
      have qw : q 1=w := by
        apply mul_left_cancel₀ hs.ne'
        rw [hqA] at hqB
        linarith only [hqB,hw]
      have pa := hp; have qa := hq
      unfold sphere dot at pa qa
      rw [hpa,pv] at pa
      rw [hqA,qw] at qa
      have ph : p 2=h ∨ p 2= -h := by
        have eq : (p 2-h)*(p 2+h)=0 := by nlinarith only [pa,hsq]
        rcases mul_eq_zero.mp eq with e|e <;> [left;right] <;> linarith
      have qH : q 2=H ∨ q 2= -H := by
        have eq : (q 2-H)*(q 2+H)=0 := by nlinarith only [qa,Hsq]
        rcases mul_eq_zero.mp eq with e|e <;> [left;right] <;> linarith
      apply Real.arccos_le_arccos
      unfold dot
      rw [hpa,hqA,pv,qw]
      rcases ph with e|e <;> rcases qH with f|f <;> rw [e,f] <;> nlinarith only [mul_nonneg hpos Hpos]
  · constructor
    · intro hi
      by_cases endp : π≤δ
      · exact Or.inl endp
      · right
        have hh := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith : δ≤π) hi
        rwa [Real.cos_arccos l u] at hh
    · rintro (endp|hcos)
      · exact le_trans (Real.arccos_le_pi _) endp
      · by_cases endp : π≤δ
        · exact le_trans (Real.arccos_le_pi _) endp
        · simpa only [Real.arccos_cos hδ (by linarith : δ≤π)] using Real.arccos_le_arccos hcos

set_option maxHeartbeats 800000 in
private theorem exampleSphere :
    sphere pole ∧ sphere first ∧ sphere middle ∧ sphere last ∧
    separation (1/2) pole first = π/4 ∧ separation (1/2) pole middle = π/4 ∧
    separation (1/2) pole last = π/4 ∧ separation (1/2) first middle = π/6 ∧
    separation (1/2) first last = π/3 ∧ separation (1/2) middle last = π/6 ∧
    ∃ δmin : ℝ, IsLeast (comparisons (cos (π/4)) (sin (π/4))
      (cos (π/4)) (cos (π/6)) (cos (π/4)) (cos (π/3))) δmin ∧
      separation (1/2) middle last < δmin := by
  have p := Real.pi_pos
  have s2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have s3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have pos2 := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  have pos3 := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)
  have ac : arccos (1/2) = π/3 := by
    rw [← Real.cos_pi_div_three]; exact Real.arccos_cos (by linarith) (by linarith)
  have an : arccos (-1/2) = 2*π/3 := by
    rw [show (-1:ℝ)/2 = -(1/2) by ring, Real.arccos_neg,ac];ring
  have pair : dot middle last = 1/2 := by
    change (1/2:ℝ)*(-1/2)+(sqrt 3/2)*(sqrt 3/2)+0*0=1/2
    nlinarith only [s3]
  have dist : separation (1/2) middle last = π/6 := by rw [separation,pair,ac];ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,dist,?_⟩
  · change (0:ℝ)*0+0*0+1*1=1; norm_num
  · change (1:ℝ)*1+0*0+0*0=1; norm_num
  · change (1/2:ℝ)*(1/2)+(sqrt 3/2)*(sqrt 3/2)+0*0=1; nlinarith only [s3]
  · change (-1/2:ℝ)*(-1/2)+(sqrt 3/2)*(sqrt 3/2)+0*0=1; nlinarith only [s3]
  · change (1/2:ℝ)*arccos (0*1+0*0+1*0)=π/4; norm_num [Real.arccos_zero] <;> ring
  · change (1/2:ℝ)*arccos (0*(1/2)+0*(sqrt 3/2)+1*0)=π/4; norm_num [Real.arccos_zero] <;> ring
  · change (1/2:ℝ)*arccos (0*(-1/2)+0*(sqrt 3/2)+1*0)=π/4; norm_num [Real.arccos_zero] <;> ring
  · change (1/2:ℝ)*arccos (1*(1/2)+0*(sqrt 3/2)+0*0)=π/6
    simp only [one_mul,zero_mul,add_zero,ac];ring
  · change (1/2:ℝ)*arccos (1*(-1/2)+0*(sqrt 3/2)+0*0)=π/3
    simp only [one_mul,zero_mul,add_zero,an];ring
  let r := sqrt 2/2
  let v := r*(sqrt 3-1)
  have r2 : r^2=1/2 := by dsimp [r];nlinarith
  have rp : 0<r := by dsimp [r];positivity
  have vr : (sqrt 3/2-r*r)/r = v := by
    apply (div_eq_iff (ne_of_gt rp)).2
    dsimp [v]; nlinarith [congrArg (fun x : ℝ => x*sqrt 3) r2]
  have wr : ((1/2:ℝ)-r*r)/r=0 := by rw [div_eq_zero_iff]; left;nlinarith
  have rad : 1-r^2-v^2 = sqrt 3 - 3/2 := by
    dsimp [v];rw [mul_pow,r2];nlinarith
  have rc : r^2+v^2≤1 := by nlinarith [sq_nonneg (sqrt 3-3/2),rad]
  have c := sphericalMin r r r (sqrt 3/2) r (1/2) (π/6) (by nlinarith) rp (by linarith)
  dsimp only at c
  rw [vr,wr] at c
  obtain ⟨mineq,_⟩ := c rc (by nlinarith)
  rw [Real.cos_pi_div_four,Real.sin_pi_div_four,Real.cos_pi_div_six,Real.cos_pi_div_three]
  refine ⟨_,mineq,?_⟩
  rw [dist]
  let h := height r v
  have hs : h^2=1-r^2-v^2 := Real.sq_sqrt (by linarith)
  have hp : 0≤h := Real.sqrt_nonneg _
  have hh : height r 0=r := by
    unfold height
    rw [show (1-r^2-(0:ℝ)^2)=r^2 by nlinarith,Real.sqrt_sq (le_of_lt rp)]
  have poly : sqrt 3 < 7/4 := by nlinarith [sq_nonneg (sqrt 3-7/4)]
  have bound : r*r+v*0+h*r < sqrt 3/2 := by
    have prod : (h*r)^2=(sqrt 3 - 3/2)/2 := by rw [mul_pow,hs,rad,r2];ring
    have gap : 0 < (sqrt 3-1)/2 := by nlinarith [sq_nonneg (sqrt 3-1)]
    have strict : h*r < (sqrt 3-1)/2 := by
      by_contra! lower
      have prodle := mul_self_le_mul_self gap.le lower
      nlinarith only [prodle,prod,poly,s3]
    nlinarith only [r2,strict]
  have minbound : -1 ≤ r*r+v*0+h*r := by nlinarith [mul_nonneg hp rp.le]
  have ac6 : arccos (sqrt 3/2)=π/6 := by
    rw [← Real.cos_pi_div_six]; exact Real.arccos_cos (by linarith) (by linarith)
  rw [← ac6]
  unfold maximumDot
  rw [hh]
  exact Real.arccos_lt_arccos minbound bound (by nlinarith only [poly])

theorem OMA.solution : type_of% @OMA.S_mo_351761.main := by
  refine ⟨sphericalMin, ?_, exampleSphere⟩
  intro a b ha ha' hb hb'
  rw [← Real.cos_sub]
  by_cases h : 0≤a-b
  · rw [abs_of_nonneg h,Real.arccos_cos h (by linarith)]
  · rw [abs_of_neg (lt_of_not_ge h), ← Real.cos_neg (a-b),
      Real.arccos_cos (by linarith) (by linarith)]
