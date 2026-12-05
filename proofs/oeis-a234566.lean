import OMAStatements.S_oeis_a234566

open OMA.S_oeis_a234566

namespace A234566

private structure Line where
  a : ℤ
  b : ℤ
  c : ℤ

private def Line.eval (l : Line) (P : ℝ × ℝ) : ℝ :=
  l.a * P.1 + l.b * P.2 - l.c

private def det (l r : Line) : ℤ := l.a * r.b - l.b * r.a

private def discr (l r s : Line) : ℤ :=
  det l r * s.c + det r s * l.c + det s l * r.c

private def denom (l r s : Line) : ℤ := 2 * |det l r| * |det r s| * |det s l|

-- Grid-point differences give integer line equations. Axial and diagonal
-- differences spanning the full grid can be scaled down for the small cases.
private theorem line_coords {n : ℕ} {A B : ℝ × ℝ} (h : IsGridLine n A B)
    (hab : A ≠ B) :
    ∃ l : Line, l.eval A = 0 ∧ l.eval B = 0 ∧ (l.a ≠ 0 ∨ l.b ≠ 0) ∧
      |l.a| ≤ (n : ℤ) - 1 ∧ |l.b| ≤ (n : ℤ) - 1 ∧
      (2 < n → |l.a| + |l.b| < 2 * ((n : ℤ) - 1) ∧
        (l.a = 0 → |l.b| < (n : ℤ) - 1) ∧ (l.b = 0 → |l.a| < (n : ℤ) - 1)) := by
  obtain ⟨P,Q,⟨i,j,hi,hj,rfl⟩,⟨k,t,hk,ht,rfl⟩,hp,hpA,hqA⟩ := h
  have hab' : A.1 ≠ B.1 ∨ A.2 ≠ B.2 := by
    by_contra! h
    exact hab (Prod.ext h.1 h.2)
  have dif : (j : ℤ) - t ≠ 0 ∨ (k : ℤ) - i ≠ 0 := by
    by_contra! h
    apply hp
    have h₁ : j = t := by exact_mod_cast sub_eq_zero.mp h.1
    have h₂ : k = i := by exact_mod_cast sub_eq_zero.mp h.2
    simp [h₁,h₂]
  simp only [cross, Prod.fst_sub, Prod.snd_sub] at hpA hqA
  let l : Line := ⟨(j : ℤ) - t, (k : ℤ) - i, (j : ℤ) * k - (i : ℤ) * t⟩
  have h₁ : l.eval A = 0 := by
    simp only [Line.eval, l, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rcases hab' with h | h
    · apply (mul_eq_zero.mp (_ : (B.1 - A.1) * _ = 0)).resolve_left (sub_ne_zero.mpr h.symm)
      linear_combination ((i : ℝ) - A.1) * hqA - ((k : ℝ) - A.1) * hpA
    · apply (mul_eq_zero.mp (_ : (B.2 - A.2) * _ = 0)).resolve_left (sub_ne_zero.mpr h.symm)
      linear_combination ((j : ℝ) - A.2) * hqA - ((t : ℝ) - A.2) * hpA
  have h₂ : l.eval B = 0 := by
    simp only [Line.eval, l, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h₁ ⊢
    linear_combination h₁ + hpA - hqA
  have ba : |l.a| ≤ (n : ℤ) - 1 := by
    dsimp [l]
    rw [abs_le]
    omega
  have bb : |l.b| ≤ (n : ℤ) - 1 := by
    dsimp [l]
    rw [abs_le]
    omega
  by_cases hmax : (|l.a| = (n : ℤ) - 1 ∨ l.a = 0) ∧
      (|l.b| = (n : ℤ) - 1 ∨ l.b = 0)
  · by_cases hn : 2 < n
    · let m : ℤ := (n : ℤ) - 1
      have hm : m ≠ 0 := by dsimp [m]; omega
      have ex (z : ℤ) (hz : |z| = m ∨ z = 0) : ∃ u : ℤ, |u| ≤ 1 ∧ z = m * u := by
        rcases hz with hz | rfl
        · rw [abs_eq (by dsimp [m]; omega : 0 ≤ m)] at hz
          rcases hz with rfl | rfl
          · exact ⟨1, by decide, by ring⟩
          · exact ⟨-1, by decide, by ring⟩
        · exact ⟨0, by decide, by ring⟩
      obtain ⟨a,ha',ha⟩ := ex l.a hmax.1
      obtain ⟨b,hb',hb⟩ := ex l.b hmax.2
      let r : Line := ⟨a,b,a * i + b * j⟩
      have hc₀ : l.c = l.a * i + l.b * j := by dsimp [l]; ring
      have hc : l.c = m * r.c := by rw [hc₀,ha,hb]; dsimp [r]; ring
      have ev (X : ℝ × ℝ) : l.eval X = (m : ℝ) * r.eval X := by
        simp only [Line.eval, ha, hb, hc, Int.cast_mul]
        ring
      rw [ev] at h₁ h₂
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      refine ⟨r,(mul_eq_zero.mp h₁).resolve_left hm',
        (mul_eq_zero.mp h₂).resolve_left hm', ?_, ?_, ?_, ?_⟩
      · change a ≠ 0 ∨ b ≠ 0
        by_contra! h
        change l.a ≠ 0 ∨ l.b ≠ 0 at dif
        simp [ha,hb,h.1,h.2] at dif
      · change |a| ≤ _
        omega
      · change |b| ≤ _
        omega
      · change _ → |a| + |b| < _ ∧ (a = 0 → |b| < (n : ℤ) - 1) ∧ (b = 0 → |a| < (n : ℤ) - 1)
        omega
    · exact ⟨l,h₁,h₂,dif,ba,bb,fun h => (hn h).elim⟩
  · refine ⟨l,h₁,h₂,dif,ba,bb,fun hn => ?_⟩
    have ha₀ : l.a = 0 → |l.a| = 0 := fun h => by simp [h]
    have hb₀ : l.b = 0 → |l.b| = 0 := fun h => by simp [h]
    omega

private theorem on_line_cross (l : Line) (hl : l.a ≠ 0 ∨ l.b ≠ 0)
    {A B C : ℝ × ℝ} (hA : l.eval A = 0) (hB : l.eval B = 0) (hC : l.eval C = 0) :
    cross (B - A) (C - A) = 0 := by
  simp only [Line.eval] at hA hB hC
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  rcases hl with h | h
  · apply (mul_eq_zero.mp (_ : (l.a : ℝ) * _ = 0)).resolve_left (by exact_mod_cast h)
    linear_combination (C.2-A.2)*(hB-hA) - (B.2-A.2)*(hC-hA)
  · apply (mul_eq_zero.mp (_ : (l.b : ℝ) * _ = 0)).resolve_left (by exact_mod_cast h)
    linear_combination (B.1-A.1)*(hC-hA) - (C.1-A.1)*(hB-hA)

private theorem nonparallel (l r : Line) (hl : l.a ≠ 0 ∨ l.b ≠ 0)
    (hr : r.a ≠ 0 ∨ r.b ≠ 0)
    {A B C : ℝ × ℝ} (hA : l.eval A = 0) (hB : l.eval B = 0)
    (hB' : r.eval B = 0) (hC : r.eval C = 0) (ha : 0 < area A B C) :
    det l r ≠ 0 := by
  intro hz
  have hz' : (det l r : ℝ) = 0 := by exact_mod_cast hz
  simp only [det, Int.cast_sub, Int.cast_mul] at hz'
  have hc' : l.eval C = 0 := by
    simp only [Line.eval] at hB hB' hC ⊢
    rcases hr with h | h
    · apply (mul_eq_zero.mp (_ : (r.a : ℝ) * _ = 0)).resolve_left (by exact_mod_cast h)
      linear_combination (r.a : ℝ)*hB + (l.a : ℝ)*(hC-hB') - (C.2-B.2)*hz'
    · apply (mul_eq_zero.mp (_ : (r.b : ℝ) * _ = 0)).resolve_left (by exact_mod_cast h)
      linear_combination (r.b : ℝ)*hB + (l.b : ℝ)*(hC-hB') + (C.1-B.1)*hz'
  simp [area,on_line_cross l hl hA hB hc'] at ha

private theorem cycle_area (A B C : ℝ × ℝ) : area B C A = area A B C := by
  unfold area
  congr 2
  unfold cross
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

private noncomputable def meet (l r : Line) : ℝ × ℝ :=
  (((l.c : ℝ)*r.b - (l.b : ℝ)*r.c)/(det l r : ℝ),
   ((l.a : ℝ)*r.c - (l.c : ℝ)*r.a)/(det l r : ℝ))

private theorem meet_eq (l r : Line) (h : det l r ≠ 0) {A : ℝ × ℝ}
    (hl : l.eval A = 0) (hr : r.eval A = 0) : meet l r = A := by
  have hh : (det l r : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [Line.eval] at hl hr
  apply Prod.ext
  · change _ / (det l r : ℝ) = A.1
    rw [div_eq_iff hh]
    simp only [det,Int.cast_sub,Int.cast_mul]
    linear_combination (l.b : ℝ) * hr - (r.b : ℝ) * hl
  · change _ / (det l r : ℝ) = A.2
    rw [div_eq_iff hh]
    simp only [det,Int.cast_sub,Int.cast_mul]
    linear_combination (r.a : ℝ) * hl - (l.a : ℝ) * hr

private theorem meet_on (l r : Line) (h : det l r ≠ 0) :
    l.eval (meet l r) = 0 ∧ r.eval (meet l r) = 0 := by
  have hh : (det l r : ℝ) ≠ 0 := by exact_mod_cast h
  constructor <;> simp only [Line.eval,meet] <;> field_simp <;>
    simp only [det,Int.cast_sub,Int.cast_mul] <;> ring

-- The area of the triangle of pairwise intersections is D² / P, where
-- D is the determinant of the three line equations and P is twice the
-- product of the absolute determinants of the three pairs of normals.
private theorem meet_area (l r s : Line) (h₁ : det l r ≠ 0)
    (h₂ : det r s ≠ 0) (h₃ : det s l ≠ 0) :
    area (meet s l) (meet l r) (meet r s) = (discr l r s : ℝ)^2 / (denom l r s : ℝ) := by
  have h₁' : (det l r : ℝ) ≠ 0 := by exact_mod_cast h₁
  have h₂' : (det r s : ℝ) ≠ 0 := by exact_mod_cast h₂
  have h₃' : (det s l : ℝ) ≠ 0 := by exact_mod_cast h₃
  have hc : cross (meet l r - meet s l) (meet r s - meet s l) =
      (discr l r s : ℝ)^2 / ((det l r : ℝ) * det r s * det s l) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub, meet]
    field_simp
    simp only [discr,det,Int.cast_sub,Int.cast_mul,Int.cast_add]
    ring
  rw [area,hc,abs_div,abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul]
  push_cast [denom]
  ring


set_option maxHeartbeats 2000000 in
private theorem rectangle (x y z a b c m : ℤ)
    (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m)
    (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) :
    |x*b-a*y + (y*c-b*z) + (z*a-c*x)| ≤ 4*m^2 := by
  have hm : 0 ≤ m := (abs_nonneg x).trans hx
  have hs : |z-y| + |x-z| + |y-x| ≤ 4*m := by
    rw [abs_le] at hx hy hz
    by_cases u : 0 ≤ z-y <;> by_cases v : 0 ≤ x-z <;> by_cases w : 0 ≤ y-x <;>
      simp_all only [not_le, abs_of_nonneg, abs_of_neg] <;> omega
  have he : x*b-a*y + (y*c-b*z) + (z*a-c*x) = a*(z-y) + b*(x-z) + c*(y-x) := by ring
  rw [he]
  calc
    _ ≤ |a*(z-y)| + |b*(x-z)| + |c*(y-x)| :=
      (abs_add_le (a*(z-y) + b*(x-z)) (c*(y-x))).trans
        (add_le_add_left (abs_add_le (a*(z-y)) (b*(x-z))) _)
    _ ≤ m * (|z-y| + |x-z| + |y-x|) := by
      simp only [abs_mul, mul_add]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    _ ≤ 4*m^2 := by
      calc
        _ ≤ m * (4*m) := mul_le_mul_of_nonneg_left hs hm
        _ = _ := by ring

private theorem sum_bound (l r s : Line) (m : ℤ)
    (hla : |l.a| ≤ m) (hlb : |l.b| ≤ m) (hra : |r.a| ≤ m) (hrb : |r.b| ≤ m)
    (hsa : |s.a| ≤ m) (hsb : |s.b| ≤ m) :
    |det l r| + |det r s| + |det s l| ≤ 4*m^2 := by
  have h₀ := rectangle l.a r.a s.a l.b r.b s.b m hla hra hsa hlb hrb hsb
  have h₁ := rectangle (-l.a) r.a s.a (-l.b) r.b s.b m
    (by simpa using hla) hra hsa (by simpa using hlb) hrb hsb
  have h₂ := rectangle l.a (-r.a) s.a l.b (-r.b) s.b m
    hla (by simpa using hra) hsa hlb (by simpa using hrb) hsb
  have h₃ := rectangle l.a r.a (-s.a) l.b r.b (-s.b) m
    hla hra (by simpa using hsa) hlb hrb (by simpa using hsb)
  change |det l r + det r s + det s l| ≤ _ at h₀
  have h₁' : |-det l r + det r s - det s l| ≤ 4*m^2 := by
    convert h₁ using 2
    unfold det
    ring
  have h₂' : |-det l r - det r s + det s l| ≤ 4*m^2 := by
    convert h₂ using 2
    unfold det
    ring
  have h₃' : |det l r - det r s - det s l| ≤ 4*m^2 := by
    convert h₃ using 2
    unfold det
    ring
  clear h₁ h₂ h₃
  rw [abs_le] at h₀ h₁' h₂' h₃'
  by_cases u : 0 ≤ det l r <;> by_cases v : 0 ≤ det r s <;> by_cases w : 0 ≤ det s l <;>
    simp_all only [not_le, abs_of_nonneg, abs_of_neg] <;> omega

-- The pair determinants sum in absolute value to at most 4m².
-- The three-variable arithmetic-geometric mean bound then controls P.
private theorem product_bound (l r s : Line) (m : ℤ)
    (hla : |l.a| ≤ m) (hlb : |l.b| ≤ m) (hra : |r.a| ≤ m) (hrb : |r.b| ≤ m)
    (hsa : |s.a| ≤ m) (hsb : |s.b| ≤ m) :
    27 * denom l r s ≤ 128*m^6 := by
  have hm : 0 ≤ m := (abs_nonneg _).trans hla
  let x := |det l r|
  let y := |det r s|
  let z := |det s l|
  let t := 4*m^2
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hz : 0 ≤ z := abs_nonneg _
  have hsum : x+y+z ≤ t := sum_bound l r s m hla hlb hra hrb hsa hsb
  have hxy : 4*x*y ≤ (t-z)^2 := by
    calc
      _ ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
      _ ≤ _ := by
        gcongr
        omega
  have hh := mul_le_mul_of_nonneg_left hxy (show 0 ≤ 27*z by omega)
  have hp : 0 ≤ (t-3*z)^2 * (4*t-3*z) := mul_nonneg (sq_nonneg _) (by omega)
  change 27*(2*x*y*z) ≤ _
  calc
    _ ≤ 2*t^3 := by nlinarith only [hh,hp]
    _ = _ := by dsimp [t]; ring

private def through (i j k t : ℕ) : Line :=
  ⟨(j : ℤ)-t, (k : ℤ)-i, (j : ℤ)*k-i*t⟩

private def Supported (n : ℕ) (l : Line) : Prop :=
  ∃ i j k t : ℕ, i < n ∧ j < n ∧ k < n ∧ t < n ∧ (i ≠ k ∨ j ≠ t) ∧
    l = through i j k t

private theorem supported_grid {l : Line} {n : ℕ} {A B : ℝ × ℝ}
    (h : Supported n l) (ha : l.eval A = 0) (hb : l.eval B = 0) :
    IsGridLine n A B := by
  obtain ⟨i,j,k,t,hi,hj,hk,ht,hd,rfl⟩ := h
  have hn : (through i j k t).a ≠ 0 ∨ (through i j k t).b ≠ 0 := by
    dsimp [through]
    omega
  let P : ℝ × ℝ := (i,j)
  let Q : ℝ × ℝ := (k,t)
  have hp : (through i j k t).eval P = 0 := by
    simp [through, Line.eval, P]
    ring
  have hq : (through i j k t).eval Q = 0 := by
    simp [through, Line.eval, Q]
    ring
  refine ⟨P,Q,⟨i,j,hi,hj,rfl⟩,⟨k,t,hk,ht,rfl⟩,?_,
    on_line_cross _ hn ha hb hp,on_line_cross _ hn ha hb hq⟩
  intro h
  have h₁ : (i : ℝ) = k := congrArg Prod.fst h
  have h₂ : (j : ℝ) = t := congrArg Prod.snd h
  exact hd.elim (fun hn => hn (by exact_mod_cast h₁)) (fun hn => hn (by exact_mod_cast h₂))

private theorem witness {n : ℕ} {l r s : Line} (hl : Supported n l) (hr : Supported n r)
    (hs : Supported n s) (hd : discr l r s = 1 ∨ discr l r s = -1)
    (hp : 0 < denom l r s) :
    ∃ A B C : ℝ × ℝ, IsGridTriangle n A B C ∧ area A B C = 1 / (denom l r s : ℝ) := by
  have nz₁ : det l r ≠ 0 := by intro hz; simp [denom,hz] at hp
  have nz₂ : det r s ≠ 0 := by intro hz; simp [denom,hz] at hp
  have nz₃ : det s l ≠ 0 := by intro hz; simp [denom,hz] at hp
  have ha := meet_area l r s nz₁ nz₂ nz₃
  rcases hd with hd | hd <;> norm_num [hd] at ha
  all_goals
    refine ⟨meet s l,meet l r,meet r s,⟨?_,?_,?_,?_⟩,by simpa only [one_div] using ha⟩
    · rw [ha]
      exact inv_pos.mpr (by exact_mod_cast hp)
    · exact supported_grid hl (meet_on _ _ nz₃).2 (meet_on _ _ nz₁).1
    · exact supported_grid hr (meet_on _ _ nz₁).2 (meet_on _ _ nz₂).1
    · exact supported_grid hs (meet_on _ _ nz₂).2 (meet_on _ _ nz₃).1

private theorem areaEncoding {n : ℕ} {A B C : ℝ × ℝ} (h : IsGridTriangle n A B C) :
    ∃ l r s : Line,
      (∀ t ∈ [l,r,s], |t.a| ≤ (n : ℤ)-1 ∧ |t.b| ≤ (n : ℤ)-1 ∧
        (2 < n → |t.a|+|t.b| < 2*((n : ℤ)-1) ∧
          (t.a = 0 → |t.b| < (n : ℤ)-1) ∧ (t.b = 0 → |t.a| < (n : ℤ)-1))) ∧
      0 < denom l r s ∧ discr l r s ≠ 0 ∧
      area A B C = (discr l r s : ℝ)^2 / (denom l r s : ℝ) := by
  obtain ⟨ha,hl,hr,hs⟩ := h
  have hne (X Y Z : ℝ × ℝ) (hh : 0 < area X Y Z) : X ≠ Y := by
    rintro rfl
    simp [area,cross] at hh
  have hb : 0 < area B C A := by rwa [cycle_area]
  have hc : 0 < area C A B := by rwa [cycle_area]
  obtain ⟨l,lA,lB,ln,la,lb,lt⟩ := line_coords hl (hne _ _ _ ha)
  obtain ⟨r,rB,rC,rn,ra,rb,rt⟩ := line_coords hr (hne _ _ _ hb)
  obtain ⟨s,sC,sA,sn,sa,sb,st⟩ := line_coords hs (hne _ _ _ hc)
  have nz₁ := nonparallel l r ln rn lA lB rB rC ha
  have nz₂ := nonparallel r s rn sn rB rC sC sA hb
  have nz₃ := nonparallel s l sn ln sC sA lA lB hc
  have hp : 0 < denom l r s := by
    unfold denom
    exact mul_pos (mul_pos (mul_pos (by decide) (abs_pos.mpr nz₁)) (abs_pos.mpr nz₂)) (abs_pos.mpr nz₃)
  have he := meet_area l r s nz₁ nz₂ nz₃
  rw [meet_eq s l nz₃ sA lA, meet_eq l r nz₁ lB rB, meet_eq r s nz₂ rC sC] at he
  refine ⟨l,r,s,?_,hp,?_,he⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨la,lb,lt⟩
    · exact ⟨ra,rb,rt⟩
    · exact ⟨sa,sb,st⟩
  · intro hz
    simp [he,hz] at ha


-- For m = 2 and m = 3, check the possible normalized normals directly.
private def smallCheck (m u : ℕ) (a c e : Fin (m+1)) (b d f : Fin (2*m+1)) : Prop :=
  let x : ℤ := (a.val : ℤ)
  let y : ℤ := (b.val : ℤ)-m
  let z : ℤ := (c.val : ℤ)
  let w : ℤ := (d.val : ℤ)-m
  let v : ℤ := (e.val : ℤ)
  let t : ℤ := (f.val : ℤ)-m
  let good (x y : ℤ) := |x| + |y| < 2*(m : ℤ) ∧
    (x = 0 → |y| < m) ∧ (y = 0 → |x| < m)
  good x y → good z w → good v t →
  2 * |x*w-y*z| * |z*t-w*v| * |v*y-t*x| ≤ (u : ℤ)

private instance (m u) (a c e : Fin (m+1)) (b d f : Fin (2*m+1)) : Decidable (smallCheck m u a c e b d f) :=
  by unfold smallCheck; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem smallCheck₂ : ∀ a c e b d f, smallCheck 2 120 a c e b d f := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem smallCheck₃ : ∀ a c e b d f, smallCheck 3 3080 a c e b d f := by
  decide +kernel

private def reverseNormal (l : Line) : Line := ⟨-l.a,-l.b,-l.c⟩

private def orient (l : Line) : Line :=
  if l.a < 0 then reverseNormal l else l

private theorem orient_det (l r : Line) : |det (orient l) (orient r)| = |det l r| := by
  have hl (u v : Line) : det (reverseNormal u) v = -det u v := by
    simp only [reverseNormal,det]
    ring
  have hr (u v : Line) : det u (reverseNormal v) = -det u v := by
    simp only [reverseNormal,det]
    ring
  unfold orient
  split <;> split <;> simp only [hl,hr,abs_neg]

private theorem smallBound (m u : ℕ) (test : ∀ a c e b d f, smallCheck m u a c e b d f)
    (l r s : Line)
    (h : ∀ t ∈ [l,r,s], |t.a| ≤ m ∧ |t.b| ≤ m ∧ |t.a|+|t.b| < 2*(m : ℤ) ∧
      (t.a = 0 → |t.b| < m) ∧ (t.b = 0 → |t.a| < m)) :
    denom l r s ≤ (u : ℤ) := by
  have good (t : Line) (ht : t ∈ [l,r,s]) :
      0 ≤ (orient t).a ∧ |(orient t).a| ≤ m ∧ |(orient t).b| ≤ m ∧
        |(orient t).a|+|(orient t).b| < 2*(m : ℤ) ∧
        ((orient t).a = 0 → |(orient t).b| < m) ∧
        ((orient t).b = 0 → |(orient t).a| < m) := by
    have hh := h t ht
    by_cases ht' : t.a < 0
    · simp only [orient,if_pos ht',reverseNormal,abs_neg,neg_eq_zero]
      exact ⟨by omega,hh⟩
    · simp only [orient,if_neg ht']
      exact ⟨by omega,hh⟩
  have hl := good l (by simp)
  have hr := good r (by simp)
  have hs := good s (by simp)
  have enc₀ (x : ℤ) (h₀ : 0 ≤ x) (hx : |x| ≤ (m : ℤ)) :
      ∃ i : Fin (m+1), (i.val : ℤ) = x := by
    rw [abs_of_nonneg h₀] at hx
    exact ⟨⟨x.toNat,by omega⟩,by dsimp; omega⟩
  have enc (x : ℤ) (hx : |x| ≤ (m : ℤ)) : ∃ i : Fin (2*m+1), (i.val : ℤ)-m = x := by
    rw [abs_le] at hx
    refine ⟨⟨(x+m).toNat, by omega⟩, by dsimp; omega⟩
  obtain ⟨a,ha⟩ := enc₀ (orient l).a hl.1 hl.2.1
  obtain ⟨b,hb⟩ := enc (orient l).b hl.2.2.1
  obtain ⟨c,hc⟩ := enc₀ (orient r).a hr.1 hr.2.1
  obtain ⟨d,hd⟩ := enc (orient r).b hr.2.2.1
  obtain ⟨e,he⟩ := enc₀ (orient s).a hs.1 hs.2.1
  obtain ⟨f,hf⟩ := enc (orient s).b hs.2.2.1
  have ht := test a c e b d f
  unfold smallCheck at ht
  rw [ha,hb,hc,hd,he,hf] at ht
  have hh : denom (orient l) (orient r) (orient s) ≤ (u : ℤ) :=
    ht hl.2.2.2 hr.2.2.2 hs.2.2.2
  simpa only [denom,orient_det] using hh

private def strong (m : ℕ) (k : ℤ) : Prop :=
  if m = 2 then 120 ≤ 4*k else if m = 3 then 3080 ≤ 4*k else 128*(m : ℤ)^6 ≤ 108*k

private theorem support_through {n i j k t : ℕ}
    (hi : i < n) (hj : j < n) (hk : k < n) (ht : t < n) (h : i ≠ k ∨ j ≠ t) :
    Supported n (through i j k t) :=
  ⟨i,j,k,t,hi,hj,hk,ht,h,rfl⟩

set_option maxRecDepth 2048 in
private theorem strongWitness (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℤ, 0 < k ∧ (∃ A B C : ℝ × ℝ, IsGridTriangle (m+1) A B C ∧
      area A B C = 1 / (k : ℝ)) ∧ strong m k := by
  by_cases hsmall : m ≤ 9
  · interval_cases m
    · refine ⟨4, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 0) (j := 1) (k := 1) (t := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 0) (k := 1) (t := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 1) (j := 0) (k := 1) (t := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
    · refine ⟨30, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 0) (j := 1) (k := 2) (t := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 1) (j := 0) (k := 2) (t := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 1) (j := 0) (k := 2) (t := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
    · refine ⟨770, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 0) (j := 2) (k := 1) (t := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 1) (k := 3) (t := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 0) (k := 2) (t := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
    · refine ⟨5148, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 0) (j := 3) (k := 3) (t := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 1) (k := 4) (t := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 1) (j := 0) (k := 4) (t := 4)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
    · refine ⟨30566, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 1) (j := 4) (k := 4) (t := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 3) (k := 5) (t := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 0) (k := 4) (t := 5)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
    · refine ⟨89900, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 0) (j := 5) (k := 5) (t := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 2) (k := 6) (t := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 1) (j := 0) (k := 6) (t := 6)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
    · refine ⟨219960, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 0) (j := 5) (k := 6) (t := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 1) (k := 7) (t := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 3) (j := 0) (k := 5) (t := 7)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
    · refine ⟨614460, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 0) (j := 7) (k := 7) (t := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 3) (k := 8) (t := 4)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 1) (j := 0) (k := 8) (t := 8)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
    · refine ⟨1146596, by decide, ?_, by unfold strong; decide⟩
      exact witness
        (support_through (i := 0) (j := 8) (k := 8) (t := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 0) (j := 1) (k := 9) (t := 6)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (support_through (i := 2) (j := 0) (k := 9) (t := 9)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide)
  · -- Use the largest even side-length q ≤ m. These three grid lines
    -- have D = 1 and give the required bound throughout q ≤ m ≤ q+1.
    let u := (m-10)/2
    let q := 2*u+10
    have hq : q ≤ m ∧ m ≤ q+1 := by dsimp [q,u]; omega
    let l := through 0 (2*u+9) (2*u+9) 1
    let r := through 0 (u+4) (2*u+10) (u+5)
    let s := through 1 0 (2*u+10) (2*u+10)
    have hl : Supported (m+1) l := by
      apply support_through <;> dsimp [q] at hq <;> omega
    have hr : Supported (m+1) r := by
      apply support_through <;> dsimp [q] at hq <;> omega
    have hs : Supported (m+1) s := by
      apply support_through <;> dsimp [q] at hq <;> omega
    have hd : discr l r s = 1 := by
      dsimp [discr,det,l,r,s,through]
      ring
    let x : ℤ := u
    have hx : 0 ≤ x := by exact Int.natCast_nonneg u
    have ha : det l r = 4*x^2+38*x+89 := by
      dsimp [det,l,r,through,x]
      ring
    have hb : det r s = 4*x^2+38*x+91 := by
      dsimp [det,r,s,through,x]
      ring
    have hc : det s l = -(2*(2*x+9)^2) := by
      dsimp [det,s,l,through,x]
      ring
    have hp : denom l r s =
        4*(2*x+9)^2*(4*x^2+38*x+89)*(4*x^2+38*x+91) := by
      rw [denom,ha,hb,hc,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*(2*x+9)^2),
        abs_of_nonneg (by positivity : 0 ≤ 4*x^2+38*x+89),
        abs_of_nonneg (by positivity : 0 ≤ 4*x^2+38*x+91)]
      ring
    have hpos : 0 < denom l r s := by rw [hp]; positivity
    refine ⟨denom l r s,hpos,witness hl hr hs (Or.inl hd) hpos,?_⟩
    simp only [strong, if_neg (show m ≠ 2 by omega), if_neg (show m ≠ 3 by omega)]
    have hle : (m : ℤ) ≤ 2*x+11 := by dsimp [q] at hq; dsimp [x]; omega
    calc
      _ ≤ 128*(2*x+11)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 6) (by decide)
      _ ≤ _ := by
        apply sub_nonneg.mp
        rw [hp]
        have he : 108*(4*(2*x+9)^2*(4*x^2+38*x+89)*(4*x^2+38*x+91)) -
            128*(2*x+11)^6 =
            19456*x^6 + 503808*x^5 + 5309952*x^4 + 28852736*x^3 +
              83650560*x^2 + 117926592*x + 56640400 := by ring
        rw [he]
        exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg (by decide) (pow_nonneg hx 6)) (mul_nonneg (by decide) (pow_nonneg hx 5)))
          (mul_nonneg (by decide) (pow_nonneg hx 4))) (mul_nonneg (by decide) (pow_nonneg hx 3)))
          (mul_nonneg (by decide) (pow_nonneg hx 2))) (mul_nonneg (by decide) hx)) (by decide)

private theorem allAreas (m : ℕ) {A B C : ℝ × ℝ} (h : IsGridTriangle (m+1) A B C) :
    ∃ p d : ℤ, 0 < p ∧ d ≠ 0 ∧ area A B C = (d : ℝ)^2 / (p : ℝ) ∧
      27*p ≤ 128*(m : ℤ)^6 ∧ (m = 2 → p ≤ 120) ∧ (m = 3 → p ≤ 3080) := by
  obtain ⟨l,r,s,hh,hp,hd,ha⟩ := areaEncoding h
  push_cast at hh
  simp only [add_sub_cancel_right] at hh
  have hl := hh l (by simp)
  have hr := hh r (by simp)
  have hs := hh s (by simp)
  refine ⟨denom l r s,discr l r s,hp,hd,ha,
    product_bound l r s m hl.1 hl.2.1 hr.1 hr.2.1 hs.1 hs.2.1,?_,?_⟩
  · rintro rfl
    exact smallBound 2 120 smallCheck₂ l r s fun t ht =>
      ⟨(hh t ht).1, (hh t ht).2.1, (hh t ht).2.2 (by decide)⟩
  · rintro rfl
    exact smallBound 3 3080 smallCheck₃ l r s fun t ht =>
      ⟨(hh t ht).1, (hh t ht).2.1, (hh t ht).2.2 (by decide)⟩

private theorem square_ge_one {d : ℤ} (hd : d ≠ 0) : (1 : ℝ) ≤ (d : ℝ)^2 := by
  have h : 1 ≤ |d| := by
    have hp := abs_pos.mpr hd
    omega
  have h' : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h
  rw [← sq_abs]
  nlinarith [sq_nonneg (|(d : ℝ)| - 1)]

end A234566

open A234566 in
theorem OMA.solution : type_of% @OMA.S_oeis_a234566.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨w,hw,htri,hwstrong⟩ := strongWitness m hm
  classical
  let P (k : ℕ) := 0 < k ∧ ∃ A B C : ℝ × ℝ, IsGridTriangle (m+1) A B C ∧
      area A B C = 1 / (k : ℝ)
  let cap := 128*m^6
  have bounded (k : ℕ) (hk : P k) : k ≤ cap := by
    obtain ⟨hk,A,B,C,ht,he⟩ := hk
    obtain ⟨p,d,hp,hd,ha,hbound,_,_⟩ := allAreas m ht
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have he' : (1 : ℝ) / k = (d : ℝ)^2 / p := he.symm.trans ha
    have he'' := (div_eq_div_iff hk'.ne' hp'.ne').mp he'
    have hkp : (k : ℝ) ≤ p := by
      have hm' := mul_le_mul_of_nonneg_right (square_ge_one hd) hk'.le
      linarith
    have hc : (k : ℤ) ≤ p := by exact_mod_cast hkp
    have hcap : (k : ℤ) ≤ 128*(m : ℤ)^6 := by omega
    exact_mod_cast hcap
  have hcast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw.le
  have hcast' : (w.toNat : ℝ) = (w : ℝ) := by exact_mod_cast hcast
  have hPw : P w.toNat := by
    refine ⟨by omega,?_⟩
    rwa [hcast']
  -- Maximize the integer reciprocal among triangles attaining one.
  let k := Nat.findGreatest P cap
  have hk : P k := Nat.findGreatest_spec (bounded _ hPw) hPw
  refine ⟨k,hk.1,hk.2,?_⟩
  intro A B C ht
  obtain ⟨p,d,hp,hd,ha,hbound,hb₂,hb₃⟩ := allAreas m ht
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk.1
  by_cases hunit : |d| = 1
  · have hunit' : |(d : ℝ)| = 1 := by exact_mod_cast hunit
    have hsq : (d : ℝ)^2 = 1 := by rw [← sq_abs,hunit']; norm_num
    have hpcast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp.le
    have hpcast' : (p.toNat : ℝ) = (p : ℝ) := by exact_mod_cast hpcast
    have hPp : P p.toNat :=
      ⟨by omega,A,B,C,ht,by rwa [hsq, ← hpcast'] at ha⟩
    have hpk : p.toNat ≤ k := Nat.le_findGreatest (bounded _ hPp) hPp
    rw [ha,hsq, ← hpcast']
    exact one_div_le_one_div_of_le (by exact_mod_cast hPp.1) (by exact_mod_cast hpk)
  · -- The explicit triangle bounds the area from below when D² ≥ 4.
    have hd₂ : 2 ≤ |d| := by have := abs_pos.mpr hd; omega
    have hd₂' : (2 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast hd₂
    have hsq : (4 : ℝ) ≤ (d : ℝ)^2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|(d : ℝ)| - 2)]
    have hwk : w.toNat ≤ k := Nat.le_findGreatest (bounded _ hPw) hPw
    have hpw : p ≤ 4*w := by
      by_cases h₂ : m = 2
      · simp [strong,h₂] at hwstrong
        exact (hb₂ h₂).trans hwstrong
      by_cases h₃ : m = 3
      · simp [strong,h₃] at hwstrong
        exact (hb₃ h₃).trans hwstrong
      · simp [strong,h₂,h₃] at hwstrong
        omega
    have hpw' : (p : ℝ) ≤ 4*(w : ℝ) := by exact_mod_cast hpw
    have hwk' : (w : ℝ) ≤ (k : ℝ) := by
      rw [← hcast']
      exact_mod_cast hwk
    rw [ha,div_le_div_iff₀ hk' hp']
    have hh := mul_le_mul_of_nonneg_right hsq hk'.le
    linarith
