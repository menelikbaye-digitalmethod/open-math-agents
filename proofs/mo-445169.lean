import OMAStatements.S_mo_445169

open OMA.S_mo_445169

private theorem pd_eq (p q : Plane) : pd p q = |p.1-q.1| * |p.2-q.2| :=
  abs_mul _ _

private theorem pd_null (p q : Plane) : pd p q = 0 ↔ p.1 = q.1 ∨ p.2 = q.2 := by
  simp [pd, mul_eq_zero, sub_eq_zero]

private theorem null_forward {f : Plane → Plane} (hf : PCont f) (p q : Plane) (h : pd p q = 0) :
    pd (f p) (f q) = 0 := by
  by_contra hn
  have hp : 0 < pd (f p) (f q) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
  obtain ⟨δ, hδ, hlt⟩ := hf p _ hp
  exact (lt_irrefl _) (hlt q (h ▸ hδ))

private theorem null_iff (f : Plane ≃ Plane) (hf : PCont f) (hi : PCont f.symm) (p q : Plane) :
    ((f p).1 = (f q).1 ∨ (f p).2 = (f q).2) ↔ p.1 = q.1 ∨ p.2 = q.2 := by
  simp only [← pd_null]
  exact ⟨fun h => by simpa using null_forward hi (f p) (f q) h, null_forward hf p q⟩

private theorem swap_pd (p q : Plane) : pd p.swap q.swap = pd p q := by
  simp [pd, mul_comm]

private theorem swap_out {f : Plane → Plane} (h : PCont f) : PCont (fun p => (f p).swap) := by
  intro p ε hε
  obtain ⟨δ, hδ, H⟩ := h p ε hε
  exact ⟨δ, hδ, fun q hq => (swap_pd _ _) ▸ H q hq⟩

private theorem swap_in {f : Plane → Plane} (h : PCont f) : PCont (fun p => f p.swap) := by
  intro p ε hε
  obtain ⟨δ, hδ, H⟩ := h p.swap ε hε
  exact ⟨δ, hδ, fun q hq => H q.swap (by rwa [swap_pd])⟩

private theorem split (f : Plane ≃ Plane) (hf : PCont f) (hi : PCont f.symm)
    (hne : (f (0,0)).1 ≠ (f (1,0)).1) (hs : (f (0,0)).2 = (f (1,0)).2) :
    ∃ g h : ℝ ≃ ℝ, ∀ p : Plane, f p = (g p.1, h p.2) := by
  have N := null_iff f hf hi
  have row (x : ℝ) : (f (x,0)).2 = (f (0,0)).2 := by
    have A := (N (x,0) (0,0)).2 (Or.inr rfl)
    have B := (N (x,0) (1,0)).2 (Or.inr rfl)
    grind only
  have gx : Function.Injective (fun x : ℝ => (f (x,0)).1) := by
    intro a b hab
    exact congrArg Prod.fst (f.injective (Prod.ext hab ((row a).trans (row b).symm)))
  have fst (x y : ℝ) : (f (x,y)).1 = (f (x,0)).1 := by
    by_contra H
    have H₁ := ((N (x,y) (x,0)).2 (Or.inl rfl)).resolve_left H
    have H₂ := (N (x,y) (x+1,0)).1 (Or.inr (H₁.trans ((row x).trans (row (x+1)).symm)))
    change x = x+1 ∨ y = 0 at H₂
    rcases H₂ with H₂ | rfl
    · linarith
    · exact H rfl
  have snd (x y : ℝ) : (f (x,y)).2 = (f (0,y)).2 := by
    by_cases hx : x = 0
    · subst x; rfl
    have H := (N (x,y) (0,y)).2 (Or.inr rfl)
    exact H.resolve_left (fun H => hx (gx ((fst x y).symm.trans (H.trans (fst 0 y)))))
  have gy : Function.Injective (fun y : ℝ => (f (0,y)).2) := by
    intro a b hab
    exact congrArg Prod.snd (f.injective (Prod.ext ((fst 0 a).trans (fst 0 b).symm) hab))
  have sx : Function.Surjective (fun x : ℝ => (f (x,0)).1) := by
    intro a
    obtain ⟨⟨x,y⟩, hp⟩ := f.surjective (a,0)
    exact ⟨x,(fst x y).symm.trans (congrArg Prod.fst hp)⟩
  have sy : Function.Surjective (fun y : ℝ => (f (0,y)).2) := by
    intro a
    obtain ⟨⟨x,y⟩, hp⟩ := f.surjective (0,a)
    exact ⟨y,(snd x y).symm.trans (congrArg Prod.snd hp)⟩
  exact ⟨Equiv.ofBijective _ ⟨gx,sx⟩, Equiv.ofBijective _ ⟨gy,sy⟩,
    fun p => Prod.ext (fst p.1 p.2) (snd p.1 p.2)⟩

private def Coord (g h : ℝ → ℝ) : Plane → Plane := fun p => (g p.1, h p.2)

private theorem coord_comm {g h : ℝ → ℝ} (H : PCont (Coord g h)) : PCont (Coord h g) :=
  swap_in (swap_out H)

private theorem cont_left {g h : ℝ ≃ ℝ} (H : PCont (Coord g h)) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have D : 0 < |h 0 - h 1| := abs_pos.mpr (sub_ne_zero.mpr (fun e => zero_ne_one (h.injective e)))
  obtain ⟨δ, hδ, K⟩ := H (x,0) (ε*|h 0-h 1|) (mul_pos hε D)
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have hp : pd (x,0) (u,1) < δ := by
    rw [pd_eq]; change |x-u| * |(0:ℝ)-1| < δ
    simpa [abs_sub_comm, Real.dist_eq] using hu
  have hk := K (u,1) hp
  rw [pd_eq] at hk
  change |g x - g u| * |h 0-h 1| < ε * |h 0-h 1| at hk
  simpa [abs_sub_comm, Real.dist_eq] using lt_of_mul_lt_mul_right hk (le_of_lt D)

private theorem one_sided (h : ℝ ≃ ℝ) (hc : Continuous h) :
    ∃ y c L : ℝ, 0 < c ∧ 0 < L ∧ ∀ t, 0 ≤ t → t ≤ L → c*t ≤ |h y - h (y-t)| := by
  let σ : ℝ := if h 0 < h 1 then 1 else -1
  have hs : |σ| = 1 := by simp [σ, apply_ite abs]
  have hd : 0 < σ * (h 1 - h 0) := by
    have hu : h 1 ≠ h 0 := fun e => one_ne_zero (h.injective e)
    dsimp [σ]
    split_ifs with h01
    · linarith
    · have h10 : h 1 < h 0 := lt_of_le_of_ne (le_of_not_gt h01) hu
      linarith
  let c := σ * (h 1-h 0) / 2
  have hc' : 0 < c := by dsimp [c]; positivity
  let F : ℝ → ℝ := fun u => σ * h u - c*u
  have FC : Continuous F := (continuous_const.mul hc).sub (continuous_const.mul continuous_id)
  obtain ⟨y, hy, hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
      ⟨1, by simp⟩ FC.continuousOn
  have hF : F 0 < F 1 := by dsimp [F,c]; nlinarith
  have hy' : 0 < y := by
    have h0 : 0 ≤ y := hy.1
    by_contra! H
    have e : y = 0 := le_antisymm H h0
    have M : F 1 ≤ F y := hm (by simp : (1:ℝ) ∈ Set.Icc 0 1)
    linarith [e ▸ M]
  refine ⟨y,c,y,hc',hy',fun t ht ht' => ?_⟩
  have hp : y-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht', (sub_le_self _ ht).trans hy.2⟩
  have H : F (y-t) ≤ F y := hm hp
  have H' : c*t ≤ σ * (h y-h (y-t)) := by dsimp [F] at H; nlinarith
  calc
    c*t ≤ σ * (h y-h (y-t)) := H'
    _ ≤ |σ * (h y-h (y-t))| := le_abs_self _
    _ = |h y-h (y-t)| := by rw [abs_mul, hs, one_mul]

private theorem affine_left {g h : ℝ ≃ ℝ} (H : PCont (Coord g h)) (x : ℝ) :
    ∃ B > 0, ∀ u, |g x-g u| ≤ B*(1+|x-u|) := by
  obtain ⟨y,c,L,hc,hL,hlin⟩ := one_sided h (cont_left (coord_comm H))
  obtain ⟨δ,hδ,K⟩ := H (x,y) 1 zero_lt_one
  let D := min L (δ/2)
  have hD : 0 < D := lt_min hL (by positivity)
  refine ⟨(c*D)⁻¹, by positivity, fun u => ?_⟩
  let t := D/(1+|x-u|)
  have ht : 0 < t := by dsimp [t]; positivity
  have htd : t * (1+|x-u|) = D := by dsimp [t]; field_simp
  have htL : t ≤ L := by
    have d := min_le_left L (δ/2)
    dsimp [D] at htd
    nlinarith [mul_nonneg ht.le (abs_nonneg (x-u))]
  have hp : pd (x,y) (u,y-t) < δ := by
    rw [pd_eq]
    change |x-u| * |y-(y-t)| < δ
    rw [show y-(y-t)=t by ring, abs_of_pos ht]
    have d := min_le_right L (δ/2)
    dsimp [D] at htd
    nlinarith
  have HK := K (u,y-t) hp
  rw [pd_eq] at HK
  change |g x-g u| * |h y-h (y-t)| < 1 at HK
  have HB := mul_le_mul_of_nonneg_left (hlin t ht.le htL) (abs_nonneg (g x-g u))
  have E : |g x-g u| * (c*D) ≤ 1+|x-u| := by
    calc
      |g x-g u| * (c*D) = (|g x-g u| * (c*t)) * (1+|x-u|) := by rw [← htd]; ring
      _ ≤ 1 * (1+|x-u|) := mul_le_mul_of_nonneg_right (HB.trans HK.le) (by positivity)
      _ = _ := one_mul _
  rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hc hD)]
  exact E

private theorem upper_left {g h : ℝ ≃ ℝ} (H : PCont (Coord g h))
    (J : PCont (Coord g.symm h.symm)) (x : ℝ) :
    ∃ C > 0, ∀ u, |g x-g u| ≤ C*|x-u| := by
  obtain ⟨A,hA,KA⟩ := affine_left H x
  obtain ⟨B,hB,KB⟩ := affine_left (coord_comm J) (h 0)
  obtain ⟨δ,hδ,K⟩ := H (x,0) 1 zero_lt_one
  let R := 4*B/δ
  have hR : 0 < R := by dsimp [R]; positivity
  have Rh : δ*R = 4*B := by dsimp [R]; field_simp
  refine ⟨(A+1)*R+A, by positivity, fun u => ?_⟩
  let d := |x-u|
  by_cases E : x = u
  · subst u; simp [d]
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr E)
  by_cases hdR : 1 ≤ R*d
  · calc
      |g x-g u| ≤ A*(1+d) := KA u
      _ ≤ ((A+1)*R+A)*d := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hdR)]
  · let t := δ/(2*d)
    have ht : 0 < t := by dsimp [t]; positivity
    have htd : 2*d*t = δ := by dsimp [t]; field_simp
    have htB : 2*B ≤ t := by
      by_contra! F
      have A₁ := mul_lt_mul_of_pos_left F (show 0 < 2*d by positivity)
      have A₂ := mul_lt_mul_of_pos_left (lt_of_not_ge hdR) hδ
      linarith [show δ*(R*d) = (4*B)*d by rw [← Rh]; ring]
    have hp : pd (x,0) (u,t) < δ := by
      rw [pd_eq]; change d * |(0:ℝ)-t| < δ
      rw [zero_sub,abs_neg,abs_of_pos ht]
      linarith
    have HK := K (u,t) hp
    rw [pd_eq] at HK
    change |g x-g u| * |h 0-h t| < 1 at HK
    have HB := KB (h t)
    simp [abs_of_pos ht] at HB
    have LB : t ≤ 2 * (B * |h 0-h t|) := by nlinarith
    have M₁ := mul_le_mul_of_nonneg_left LB (abs_nonneg (g x-g u))
    have M₂ := mul_lt_mul_of_pos_left HK (show 0 < 2*B by positivity)
    have M₃ : |g x-g u| * t ≤ 2*B := by nlinarith
    have M₄ := mul_le_mul_of_nonneg_left M₃ (show 0 ≤ 2*d by positivity)
    have M₅ : |g x-g u| ≤ R*d := by
      apply (le_of_mul_le_mul_left (a := δ) _ hδ)
      calc
        δ * |g x-g u| = (2*d) * (|g x-g u| *t) := by rw [← htd]; ring
        _ ≤ (2*d) * (2*B) := M₄
        _ = δ*(R*d) := by calc
          _ = (δ*R)*d := by rw [Rh]; ring
          _ = _ := by ring
    exact M₅.trans (by nlinarith [mul_nonneg hA.le (mul_nonneg hR.le hd.le),mul_nonneg hA.le hd.le])

private theorem radial_left {g h : ℝ ≃ ℝ} (H : PCont (Coord g h))
    (J : PCont (Coord g.symm h.symm)) : Radial g := by
  intro x
  obtain ⟨C,hC,KC⟩ := upper_left H J x
  have H' : PCont (Coord g.symm.symm h.symm.symm) := H
  obtain ⟨B,hB,KB⟩ := upper_left J H' (g x)
  refine ⟨B⁻¹,C,by positivity,hC,fun y => ⟨?_, KC y⟩⟩
  have L := KB (g y)
  simp only [Equiv.symm_apply_apply] at L
  rw [inv_mul_eq_div,div_le_iff₀ hB]
  simpa [mul_comm] using L

private theorem radial_symm {g : ℝ ≃ ℝ} (H : Radial g) : Radial g.symm := by
  intro x
  obtain ⟨c,C,hc,hC,K⟩ := H (g.symm x)
  refine ⟨C⁻¹,c⁻¹,by positivity,by positivity,fun y => ?_⟩
  have L := K (g.symm y)
  simp only [Equiv.apply_symm_apply] at L
  constructor
  · rw [inv_mul_eq_div,div_le_iff₀ hC]; simpa [mul_comm] using L.2
  · rw [inv_mul_eq_div,le_div_iff₀ hc]; simpa [mul_comm] using L.1

private theorem coord_cont {g h : ℝ ≃ ℝ} (G : Radial g) (H : Radial h) : PCont (Coord g h) := by
  rintro ⟨x,y⟩ ε hε
  obtain ⟨c,A,hc,hA,KA⟩ := G x
  obtain ⟨d,B,hd,hB,KB⟩ := H y
  refine ⟨ε/(A*B),by positivity,?_⟩
  rintro ⟨u,v⟩ L
  rw [pd_eq] at L ⊢
  change |x-u| * |y-v| < ε/(A*B) at L
  change |g x-g u| * |h y-h v| < ε
  have hb := mul_lt_mul_of_pos_left L (mul_pos hA hB)
  have eq : A*B*(ε/(A*B)) = ε := by field_simp
  rw [eq] at hb
  calc
    _ ≤ (A*|x-u|)*(B*|y-v|) := mul_le_mul (KA u).2 (KB v).2 (abs_nonneg _) (by positivity)
    _ = A*B*(|x-u| * |y-v|) := by ring
    _ < ε := hb

private theorem inverse_coord (f : Plane ≃ Plane) (g h : ℝ ≃ ℝ)
    (S : ∀ p : Plane, f p = Coord g h p) : ∀ p : Plane, f.symm p = Coord g.symm h.symm p := by
  intro p
  apply f.injective
  rw [Equiv.apply_symm_apply,S]
  simp [Coord]

private theorem pair_result (f : Plane ≃ Plane) (g h : ℝ ≃ ℝ)
    (S : ∀ p : Plane, f p = Coord g h p) : (PCont f ∧ PCont f.symm) ↔ Radial g ∧ Radial h := by
  have E : (⇑f : Plane → Plane) = Coord g h := funext S
  have J : (⇑f.symm : Plane → Plane) = Coord g.symm h.symm := funext (inverse_coord f g h S)
  rw [E,J]
  exact ⟨fun ⟨H,I⟩ => ⟨radial_left H I, radial_left (coord_comm H) (coord_comm I)⟩,
    fun ⟨H,I⟩ => ⟨coord_cont H I,coord_cont (radial_symm H) (radial_symm I)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_445169.main := by
  intro f
  let F := f.trans (Equiv.prodComm ℝ ℝ)
  have EF : (⇑F : Plane → Plane) = fun p => (f p).swap := rfl
  have EI : (⇑F.symm : Plane → Plane) = fun p => f.symm p.swap := rfl
  have swap_both : (PCont f ∧ PCont f.symm) ↔ PCont F ∧ PCont F.symm := by
    rw [EF, EI]
    exact ⟨fun ⟨H,J⟩ => ⟨swap_out H, swap_in J⟩,
      fun ⟨H,J⟩ => ⟨swap_out H, swap_in J⟩⟩
  constructor
  · rintro ⟨H,J⟩
    have N := (null_iff f H J (0,0) (1,0)).2 (Or.inr rfl)
    have NE : f (0,0) ≠ f (1,0) := fun h => zero_ne_one (congrArg Prod.fst (f.injective h))
    rcases N with A|A
    · obtain ⟨H',J'⟩ := swap_both.mp ⟨H,J⟩
      have B : (F (0,0)).1 ≠ (F (1,0)).1 := fun e => NE (Prod.ext A e)
      obtain ⟨g,h,S⟩ := split F H' J' B A
      obtain ⟨G,I⟩ := (pair_result F g h S).mp ⟨H',J'⟩
      exact ⟨g,h,G,I,Or.inr (fun p => congrArg Prod.swap (S p))⟩
    · have B : (f (0,0)).1 ≠ (f (1,0)).1 := fun e => NE (Prod.ext e A)
      obtain ⟨g,h,S⟩ := split f H J B A
      obtain ⟨G,I⟩ := (pair_result f g h S).mp ⟨H,J⟩
      exact ⟨g,h,G,I,Or.inl S⟩
  · rintro ⟨g,h,G,H,S | S⟩
    · exact (pair_result f g h S).mpr ⟨G,H⟩
    · apply swap_both.mpr
      exact (pair_result F g h (fun p => congrArg Prod.swap (S p))).mpr ⟨G,H⟩
