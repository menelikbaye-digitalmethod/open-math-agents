import OMAStatements.S_mo_315481
import Mathlib

open OMA.S_mo_315481

private theorem intersections (a b d : ℝ) (D : ℝ) (hD : D = a^2+b^2) (hpos : 0 < D) :
    ∃ I : Finset ParameterCircle,
      (∀ p : ParameterCircle, p ∈ I ↔ a*p.val.1+b*p.val.2=d) ∧
      (∀ p ∈ I, (-a*p.val.2+b*p.val.1)^2 = D-d^2) ∧
      (0 < D-d^2 → I.card = 2) ∧ (D-d^2 < 0 → I = ∅) := by
  classical
  let e := Real.sqrt (D-d^2)
  have iden (x y : ℝ) : (a*x+b*y)^2+(-a*y+b*x)^2 = D*(x^2+y^2) := by rw [hD]; ring
  have cert (p : ParameterCircle) (hp : a*p.val.1+b*p.val.2=d) : (-a*p.val.2+b*p.val.1)^2 = D-d^2 := by
    have hi := iden p.val.1 p.val.2
    rw [hp, p.property, mul_one] at hi
    linarith
  by_cases h : 0 ≤ D-d^2
  · have he : e^2 = D-d^2 := Real.sq_sqrt h
    have hne := ne_of_gt hpos
    let mk (v : ℝ) (hv : v^2 = D-d^2) : ParameterCircle :=
      ⟨((a*d+b*v)/D, (b*d-a*v)/D), by
        change ((a*d+b*v)/D)^2+((b*d-a*v)/D)^2 = 1
        field_simp [hne]
        calc
          (a*d+b*v)^2+(d*b-a*v)^2 = D*(d^2+v^2) := by rw [hD]; ring
          _ = D^2 := by rw [hv]; ring⟩
    have lin (v : ℝ) (hv : v^2 = D-d^2) :
        a*(mk v hv).val.1+b*(mk v hv).val.2=d := by
      change a*((a*d+b*v)/D)+b*((b*d-a*v)/D)=d
      field_simp [hne]
      rw [hD]; ring
    have perp (v : ℝ) (hv : v^2 = D-d^2) :
        -a*(mk v hv).val.2+b*(mk v hv).val.1=v := by
      change -a*((b*d-a*v)/D)+b*((a*d+b*v)/D)=v
      field_simp [hne]
      rw [hD]; ring
    have hn : (-e)^2 = D-d^2 := by simpa using he
    let I : Finset ParameterCircle := {mk e he, mk (-e) hn}
    have mem (p : ParameterCircle) : p ∈ I ↔ a*p.val.1+b*p.val.2=d := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hp | hp)
        · rw [hp]; exact lin e he
        · rw [hp]; exact lin (-e) hn
      · intro hp
        let v := -a*p.val.2+b*p.val.1
        have hv : v^2 = D-d^2 := cert p hp
        have recov : p = mk v hv := by
          apply Subtype.ext
          apply Prod.ext
          · change p.val.1 = (a*d+b*v)/D
            apply (eq_div_iff hne).2
            rw [← hp, hD]
            dsimp [v]
            ring
          · change p.val.2 = (b*d-a*v)/D
            apply (eq_div_iff hne).2
            rw [← hp, hD]
            dsimp [v]
            ring
        have eqmk (w : ℝ) (hw : w^2 = D-d^2) (hh : v = w) : mk v hv = mk w hw := by
          apply Subtype.ext
          change ((a*d+b*v)/D, (b*d-a*v)/D) = ((a*d+b*w)/D, (b*d-a*w)/D)
          rw [hh]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans he.symm) with hh | hh
        · exact Or.inl (recov.trans (eqmk e he hh))
        · exact Or.inr (recov.trans (eqmk (-e) hn hh))
    refine ⟨I, mem, fun p hp => cert p ((mem p).mp hp), ?_, fun hn => (not_lt_of_ge h hn).elim⟩
    intro hh
    have epos : 0 < e := Real.sqrt_pos.2 hh
    have neq : mk e he ≠ mk (-e) hn := by
      intro heq
      have hp := perp e he
      rw [heq, perp (-e) hn] at hp
      linarith
    simp [I, neq]
  · refine ⟨∅, ?_, by simp, fun hp => (h hp.le).elim, by simp⟩
    intro p
    simp only [Finset.notMem_empty, false_iff]
    intro hp
    exact h ((cert p hp) ▸ sq_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_315481.main := by
  classical
  intro r c f hr hr1 hc hf
  let h := Real.sqrt (1-r^2)
  have harg : 0 < 1-r^2 := by nlinarith
  have hh : 0 < h := Real.sqrt_pos.2 harg
  have hs : h^2 = 1-r^2 := Real.sq_sqrt harg.le
  have hr0 := ne_of_gt hr
  refine ⟨h, hh, ?_, ?_, ?_⟩
  · have hl : Continuous (latitude h r) :=
      (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).prodMk continuous_const)
    have hleft : Continuous (fun x : Point => (x.1/r,x.2.1/r)) :=
      (continuous_fst.div_const r).prodMk ((continuous_fst.comp continuous_snd).div_const r)
    apply Topology.IsEmbedding.of_comp hl hleft
    convert Topology.IsEmbedding.subtypeVal using 1
    funext p
    simp [latitude, hr0]
  · intro p
    change (r*p.val.1)*(r*p.val.1)+(r*p.val.2)*(r*p.val.2)+h*h=1
    calc
      _ = r^2*(p.val.1^2+p.val.2^2)+h^2 := by ring
      _ = 1 := by rw [p.property, hs]; ring
  · intro n
    rcases n with ⟨⟨a,b,z⟩, hn⟩
    change a*a+b*b+z*z=1 at hn
    let d := -(z*h)/r
    let D := a^2+b^2
    have conv (p : ParameterCircle) : dot (a,b,z) (latitude h r p) = 0 ↔ a*p.val.1+b*p.val.2=d := by
      change a*(r*p.val.1)+b*(r*p.val.2)+z*h=0 ↔ a*p.val.1+b*p.val.2=-(z*h)/r
      rw [eq_div_iff hr0]
      constructor <;> intro h' <;> linarith only [h']
    have key : D-d^2 = (r^2-z^2)/r^2 := by
      dsimp [D, d]
      field_simp [hr0]
      linear_combination (r^2) * hn - (z^2) * hs
    have cond (hz : z^2 ≠ r^2) : f ⟨(a,b,z),hn⟩ = if z^2 < r^2 then 2*c*r / Real.sqrt (r^2-z^2) else 0 := hf ⟨(a,b,z),hn⟩ hz
    by_cases hd : 0 < D
    · obtain ⟨I, hmem, hsq, htwo, hempty⟩ := intersections a b d D rfl hd
      refine ⟨I, fun p => (hmem p).trans (conv p).symm, ?_⟩
      intro hz
      constructor
      · intro p hp heq
        have hh' := hsq p hp
        have hz' : -a*p.val.2+b*p.val.1=0 := by
          change a*(-p.val.2)+b*p.val.1+z*0=0 at heq
          linarith only [heq]
        rw [hz', zero_pow (by decide : 2 ≠ 0), key] at hh'
        exact hz (by have := (div_eq_zero_iff.mp hh'.symm).resolve_right (pow_ne_zero 2 hr0); linarith)
      · change f ⟨(a,b,z),hn⟩ = ∑ p ∈ I, c / |dot (a,b,z) (latitudeTangent p)|
        by_cases hzlt : z^2 < r^2
        · have hp' : 0 < D-d^2 := by rw [key]; exact div_pos (sub_pos.mpr hzlt) (sq_pos_of_pos hr)
          have hsqrt : Real.sqrt (D-d^2) = Real.sqrt (r^2-z^2)/r := by
            rw [key, Real.sqrt_div (sub_nonneg.mpr hzlt.le), Real.sqrt_sq hr.le]
          calc
            f ⟨(a,b,z),hn⟩ = 2*c*r / Real.sqrt (r^2-z^2) := by simpa [hzlt] using cond hz
            _ = (I.card : ℝ) * (c / Real.sqrt (D-d^2)) := by rw [htwo hp', hsqrt, div_div_eq_mul_div]; push_cast; ring
            _ = ∑ p ∈ I, c / |dot (a,b,z) (latitudeTangent p)| := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              apply Finset.sum_congr rfl
              intro p hp
              congr 1
              rw [← hsq p hp, Real.sqrt_sq_eq_abs]
              change |-a*p.val.2+b*p.val.1| = |a*(-p.val.2)+b*p.val.1+z*0|
              congr 1
              ring
        · have hneg : D-d^2 < 0 := by rw [key]; exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt hzlt) (Ne.symm hz))) (sq_pos_of_pos hr)
          simpa [hempty hneg, hzlt] using cond hz
    · have ha : a = 0 := by dsimp [D] at hd; nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by dsimp [D] at hd; nlinarith [sq_nonneg a, sq_nonneg b]
      have hzsq : z^2 = 1 := by rw [ha,hb] at hn; nlinarith
      have hz0 : z ≠ 0 := by intro hz; simp [hz] at hzsq
      refine ⟨∅, ?_, ?_⟩
      · intro p
        simp [dot, latitude, ha, hb, hz0, ne_of_gt hh]
      · intro hz
        have hnlt : ¬ z^2 < r^2 := by nlinarith
        refine ⟨by simp, ?_⟩
        simpa [hnlt] using cond hz
