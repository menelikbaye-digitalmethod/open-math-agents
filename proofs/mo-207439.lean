import OMAStatements.S_mo_207439
import Mathlib
open Set OMA.S_mo_207439
private theorem flat {L : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 L)) (hd : ∀ t ∈ Ioo 0 L, HasDerivAt f 0 t) {x : ℝ} (hx : x ∈ Icc 0 L) : f x = f 0 := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0:ℝ)) hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) (fun t ht => hd t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩) (intervalIntegrable_const)
  have : f x - f 0 = 0 := by simpa using e.symm
  exact sub_eq_zero.mp this

theorem OMA.solution : type_of% @OMA.S_mo_207439.main := by
  intro L H r z u v k hL hr hb hp d cm
  have hl : L ∈ Icc 0 L := ⟨hL.le,le_rfl⟩
  have hz : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,hL.le⟩
  have hR : 0 < r L := by
    have p : L ∈ {t | (t = 0 ∨ t = L) ∧ 0 < r t} := by rw [hb]; simp
    exact p.2
  have h0 : r 0 = 0 := by
    apply le_antisymm _ (hr 0 hz)
    by_contra! hn
    have p : (0:ℝ) ∈ {t | (t = 0 ∨ t = L) ∧ 0 < r t} := ⟨Or.inl rfl,hn⟩
    rw [hb] at p
    exact hL.ne p
  have int : ∀ t ∈ Ioo 0 L, t ∈ Icc 0 L := fun _ h => ⟨h.1.le,h.2.le⟩
  have F := fun t ht => (((d t ht).1.mul (d t ht).2.2.2.1).sub ((((d t ht).1.const_mul H).mul (d t ht).1)))
  have V t (ht : t ∈ Ioo 0 L) : v t = H*r t := by
    have E := flat (f := fun t => r t*v t-H*r t*r t) (fun t ht => (F t ht).continuousAt.continuousWithinAt) (fun t ht => (F t (int t ht)).congr_deriv (by linear_combination u t * cm t ht)) (int t ht)
    simp [h0] at E
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show r t*(v t-H*r t)=0 by linarith only [E])).resolve_left (hp t ht).ne')
  have K t (ht : t ∈ Ioo 0 L) : k t = H := by
    have E := cm t ht
    rw [V t ht] at E
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show r t*(k t-H)=0 by linarith)).resolve_left (hp t ht).ne')
  have G := fun t ht => (((d t ht).2.1.const_mul H).add (d t ht).2.2.1)
  have C t (ht : t ∈ Icc 0 L) : H*z t+u t = H*z 0+u 0 := flat (f := fun x => H*z x+u x) (fun x hx => (G x hx).continuousAt.continuousWithinAt) (fun x hx => (G x (int x hx)).congr_deriv (by rw [K x hx]; ring)) ht
  have cv : ContinuousOn (fun t => v t-H*r t) (Icc 0 L) := fun t ht => (((d t ht).2.2.2.1.sub ((d t ht).1.const_mul H)).continuousAt.continuousWithinAt)
  have VV t (ht : t ∈ Icc 0 L) : v t = H*r t := by
    have hd : closure (Ioo (0:ℝ) L) = Icc 0 L := closure_Ioo hL.ne
    have cl : IsClosed {t ∈ Icc (0:ℝ) L | v t-H*r t = 0} := isClosed_Icc.isClosed_eq cv continuousOn_const
    have sub : Ioo (0:ℝ) L ⊆ {t ∈ Icc (0:ℝ) L | v t-H*r t = 0} := fun t ht => ⟨int t ht,sub_eq_zero.mpr (V t ht)⟩
    exact sub_eq_zero.mp ((cl.closure_subset_iff.mpr sub) (hd.symm ▸ ht)).2
  by_cases h : H = 0
  · subst H
    have U t (ht : t ∈ Icc 0 L) : u t = u 0 := by simpa using C t ht
    have Z t (ht : t ∈ Icc 0 L) : z t = z 0 := flat (fun x hx => (d x hx).2.1.continuousAt.continuousWithinAt) (fun x hx => (d x (int x hx)).2.1.congr_deriv (by simpa using V x hx)) ht
    have R t (ht : t ∈ Icc 0 L) : r t = u 0*t := by
      have e := flat (f := fun x => r x-u 0*x) (fun x hx => ((d x hx).1.sub ((hasDerivAt_id x).const_mul (u 0))).continuousAt.continuousWithinAt) (fun x hx => ((d x (int x hx)).1.sub ((hasDerivAt_id x).const_mul (u 0))).congr_deriv (by simp [U x (int x hx)])) ht
      simpa [h0, sub_eq_zero] using e
    have E := R L hl
    have A := (d 0 hz).2.2.2.2
    have vv : v 0 = 0 := by simpa using VV 0 hz
    rw [vv] at A
    have U0 : u 0 = 1 := by
      rcases (sq_eq_one_iff.mp (by nlinarith : u 0 ^2=1)) with a|a
      · exact a
      · rw [a] at E; nlinarith
    simp only [U0, one_mul] at R
    left
    refine ⟨rfl, ?_⟩
    ext p
    change (∃ t ∈ Icc 0 L, p.1^2+p.2.1^2 = r t^2 ∧ p.2.2 = z t) ↔ _
    constructor
    · rintro ⟨t,ht,he,hz'⟩
      exact ⟨hz'.trans ((Z t ht).trans (Z L hl).symm), by rw [he,R t ht,R L hl]; exact pow_le_pow_left₀ ht.1 ht.2 2⟩
    · rintro ⟨he,hle⟩
      let t := Real.sqrt (p.1^2+p.2.1^2)
      have sq : t^2 = p.1^2+p.2.1^2 := Real.sq_sqrt (by positivity)
      have nn : 0 ≤ t := Real.sqrt_nonneg _
      have ht : t ∈ Icc 0 L := ⟨nn, by rw [R L hl] at hle; by_contra! hn; nlinarith [sq_lt_sq' (by linarith : -t < L) hn]⟩
      exact ⟨t,ht,by rw [R t ht,sq],he.trans ((Z L hl).trans (Z t ht).symm)⟩
  · let A := H*z 0+u 0
    have S t (ht : t ∈ Icc 0 L) : (H*r t)^2 + (H*z t-A)^2 = 1 := by
      have e : H*z t-A = -u t := by dsimp [A]; linarith [C t ht]
      rw [e, ← VV t ht]; nlinarith [(d t ht).2.2.2.2]
    have cont : ContinuousOn (fun t => H*z t) (Icc 0 L) := fun t ht => ((d t ht).2.1.const_mul H).continuousAt.continuousWithinAt
    have M : MonotoneOn (fun t => H*z t) (Icc 0 L) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L) cont
      · rw [interior_Icc]; exact fun t ht => ((d t (int t ht)).2.1.const_mul H).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [((d t (int t ht)).2.1.const_mul H).deriv, V t ht]
        nlinarith [mul_nonneg (sq_nonneg H) (hp t ht).le]
    have pole : H*z 0 = A-1 := by
      have e := S 0 hz
      simp only [h0,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at e
      rcases sq_eq_one_iff.mp e with q|q
      · have P : H*z 0 ≤ H*z L := M hz hl hL.le
        have N := sq_pos_of_ne_zero (mul_ne_zero h hR.ne')
        have b : 1 ≤ H*z L-A := by linarith
        have b2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) b 2
        linarith [S L hl]
      · linarith
    right
    refine ⟨h,A/H,?_⟩
    ext p
    change (∃ t ∈ Icc 0 L, p.1^2+p.2.1^2 = r t^2 ∧ p.2.2 = z t) ↔ _
    have scale : ∀ w s : ℝ, s+(w-A/H)^2=(1/H)^2 ↔ H^2*s+(H*w-A)^2=1 := by
      intro w s
      constructor <;> intro e
      · field_simp at e; convert e using 1 <;> ring
      · field_simp; convert e using 1 <;> ring
    constructor
    · rintro ⟨t,ht,he,hz'⟩
      refine ⟨(scale _ _).mpr ?_, ?_⟩
      · rw [he,hz']; nlinarith [S t ht]
      · rw [hz']; have le : H*z t ≤ H*z L := M ht hl ht.2; linarith
    · rintro ⟨he,hcut⟩
      have e := (scale _ _).mp he
      have lo : H*z 0 ≤ H*p.2.2 := by
        rw [pole]
        by_contra! hn
        have nn : 0 ≤ H^2*(p.1^2+p.2.1^2) := by positivity
        have gt : 1 < A-H*p.2.2 := by linarith
        nlinarith [sq_lt_sq' (by linarith : -(A-H*p.2.2) < 1) gt]
      have hi : H*p.2.2 ≤ H*z L := by linarith only [hcut]
      obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hL.le cont (show H*p.2.2 ∈ Icc (H*z 0) (H*z L) from ⟨lo,hi⟩)
      change H*z t = H*p.2.2 at eq
      have zt : p.2.2 = z t := (mul_left_cancel₀ h eq).symm
      refine ⟨t,ht,?_,zt⟩
      rw [zt] at e
      apply mul_left_cancel₀ (pow_ne_zero 2 h)
      nlinarith [S t ht]
