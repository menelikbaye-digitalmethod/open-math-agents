import OMAStatements.S_mo_250360
import Mathlib
open OMA.S_mo_250360 MeasureTheory
private lemma ib {f : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Set.Ioc 0 t, |f s| ≤ C) : |∫ s in (0:ℝ)..t, f s| ≤ C*t := by
  simpa [Set.uIoc_of_le ht, Real.norm_eq_abs, abs_of_nonneg ht] using intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := t) (C := C) (by simpa [Set.uIoc_of_le ht,Real.norm_eq_abs] using h)
private lemma estimate {p q : Pt} {t : ℝ} (H : Travel p q t) : 0 ≤ t ∧ |q.x-p.x| ≤ t ∧ |q.y-p.y| ≤ t ∧ ∀ a R : ℝ, |p.x-a|+t ≤ R → |q.z-p.z-a^2*(q.y-p.y)| ≤ (R*(2*|a|+R))*t := by
  induction H with
  | @arc p q t h =>
    obtain ⟨ht,u,v,_,_,huv,hx,hy,hz⟩ := h
    have U (s : ℝ) : |u s| ≤ 1 := by nlinarith [huv s,sq_abs (u s),sq_nonneg (v s),sq_nonneg (|u s|-1)]
    have V (s : ℝ) : |v s| ≤ 1 := by nlinarith [huv s,sq_abs (v s),sq_nonneg (u s),sq_nonneg (|v s|-1)]
    have I (s : ℝ) (hs : 0 ≤ s) : |∫ b in (0:ℝ)..s, u b| ≤ s := by simpa using ib hs (fun b _ => U b)
    refine ⟨ht,hx ▸ I t ht,?_,?_⟩
    · rw [hy]; simpa using ib ht (fun b _ => V b)
    · intro a R hR; rw [hz]; apply ib ht; intro s hs
      let X := p.x + ∫ b in (0:ℝ)..s, u b
      have hX : |X-a| ≤ R := by
        calc |X-a| = |(p.x-a)+(∫ b in (0:ℝ)..s, u b)| := by congr 1; dsimp [X]; ring
             _ ≤ _ := abs_add_le _ _
             _ ≤ R := by linarith [I s hs.1.le,hs.2]
      have hA : |X+a| ≤ 2*|a|+R := by
        calc |X+a| = |(X-a)+(a+a)| := by ring_nf
             _ ≤ _ := abs_add_le _ _
             _ ≤ _ := by linarith [abs_add_le a a]
      have h0 : 0 ≤ R := (abs_nonneg _).trans hX
      change |(X^2-a^2)*v s| ≤ _
      rw [sq_sub_sq,abs_mul,abs_mul]; calc
        _ ≤ ((2*|a|+R)*R)*1 := by gcongr <;> first | positivity | exact V s | exact hA | exact hX
        _ = _ := by ring
  | @join p q w t s h g ih jh =>
    obtain ⟨ht,hx,hy,hz⟩ := ih; obtain ⟨hs,kx,ky,kz⟩ := jh
    refine ⟨by linarith, (abs_sub_le _ q.x _).trans (by linarith), (abs_sub_le _ q.y _).trans (by linarith),?_⟩
    intro a R hR
    have f := hz a R (by linarith)
    have g := kz a R (by linarith [abs_sub_le q.x p.x a])
    calc |w.z-p.z-a^2*(w.y-p.y)| = |(w.z-q.z-a^2*(w.y-q.y))+(q.z-p.z-a^2*(q.y-p.y))| := by congr 1; ring
         _ ≤ _ := abs_add_le _ _
         _ ≤ _ := by linarith
private def X (p : Pt) (d : ℝ) : Pt := ⟨p.x+d,p.y,p.z⟩
private def Y (p : Pt) (d : ℝ) : Pt := ⟨p.x,p.y+d,p.z+p.x^2*d⟩
private lemma goX (p : Pt) (d : ℝ) : Travel p (X p d) |d| := by
  apply Travel.arc
  refine ⟨abs_nonneg _,fun _ => Real.sign d,fun _ => 0,measurable_const,measurable_const,?_,?_,?_,?_⟩ <;> simp [X,intervalIntegral.integral_const,smul_eq_mul] <;> rcases lt_trichotomy d 0 with h|h|h <;> simp [Real.sign_of_neg, Real.sign_of_pos,h,abs_of_neg,abs_of_pos]
private lemma goY (p : Pt) (d : ℝ) : Travel p (Y p d) |d| := by
  apply Travel.arc
  refine ⟨abs_nonneg _,fun _ => 0,fun _ => Real.sign d,measurable_const,measurable_const,?_,?_,?_,?_⟩ <;> simp [Y,intervalIntegral.integral_const,smul_eq_mul] <;> rcases lt_trichotomy d 0 with h|h|h <;> simp [Real.sign_of_neg, Real.sign_of_pos,h,abs_of_neg,abs_of_pos] <;> intros <;> ring
 theorem OMA.solution : type_of% @OMA.S_mo_250360.main := by
  intro p q r hr; constructor
  · intro h; obtain ⟨_,hx,hy,hz⟩ := estimate h
    exact ⟨hx,hy,by simpa [mul_assoc,mul_left_comm,mul_comm,pow_two] using hz p.x r (by simp)⟩
  · rintro ⟨hx,hy,hz⟩
    let d := if 0 ≤ p.x then r else -r
    have hd : |d| = r := by dsimp [d]; split <;> simp [hr.le]
    have hD : (p.x+d)^2-p.x^2 = r*(2*|p.x|+r) := by dsimp [d]; split_ifs with h <;> simp [abs_of_nonneg,abs_of_neg,h,lt_of_not_ge] <;> ring
    have hP : 0 < r*(2*|p.x|+r) := by positivity
    let b := (q.z-p.z-p.x^2*(q.y-p.y))/(r*(2*|p.x|+r))
    have hb : |b| ≤ r := by dsimp [b]; rw [abs_div,abs_of_pos hP,div_le_iff₀ hP]; nlinarith only [hz]
    have eqb : b*((p.x+d)^2-p.x^2) = q.z-p.z-p.x^2*(q.y-p.y) := by rw [hD]; exact div_mul_cancel₀ _ hP.ne'
    let A := X p d
    let B := Y A b
    let C := X B (-d)
    let D := Y C (q.y-p.y-b)
    have eq : X D (q.x-p.x) = q := by
      cases q with | mk x y z =>
        dsimp [A,B,C,D,X,Y] at *
        congr 1 <;> first | solve | ring | linear_combination eqb
    have path := ((((goX p d).join (goY A b)).join (goX B (-d))).join (goY C (q.y-p.y-b))).join (goX D (q.x-p.x))
    rw [eq] at path
    refine ⟨_,?_,path⟩
    rw [abs_neg,hd]; linarith [abs_sub (q.y-p.y) b]
