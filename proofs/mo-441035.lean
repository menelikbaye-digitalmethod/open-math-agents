import OMAStatements.S_mo_441035
import Mathlib
open OMA.S_mo_441035
private def lin {s} (w : Fin s → ℝ) (z : Counts s) := ∑ k, w k * z k
private theorem shift {s} (w : Fin s → ℝ) (z : Counts s) (k : Fin s) : lin w (z + Pi.single k 1) = lin w z + w k := by
 classical
 simp [lin, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite]
private theorem calcDraw {s} (p u v : Fin s → ℝ) (hp : ∑ k,p k = 1) (t : ℕ) (a b : ℝ) : draw p t (fun z => (a+lin u z)*(b+lin v z)) = a*b + t*(a*(∑ k,p k*v k)+b*(∑ k,p k*u k)+(∑ k,p k*(u k*v k))) + (t:ℝ)*(t-1)*(∑ k,p k*u k)*(∑ k,p k*v k) := by
 let U := ∑ k,p k*u k
 let V := ∑ k,p k*v k
 let W := ∑ k,p k*(u k*v k)
 change _ = a*b+t*(a*V+b*U+W)+(t:ℝ)*(t-1)*U*V
 induction t generalizing a b with
 | zero => simp [draw,lin]
 | succ t ih =>
   simp only [draw,shift]
   simp_rw [show ∀ x y z : ℝ, x+(y+z)=(x+z)+y by intros; ring, ih]
   push_cast
   let C := a*b+t*(a*V+b*U+W)+(t:ℝ)*(t-1)*U*V
   trans ∑ k, (p k*C + (p k*u k)*(b+t*V) + (p k*v k)*(a+t*U) + p k*(u k*v k))
   · apply Finset.sum_congr rfl; intro k _; dsimp only [C]; ring
   · simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]; change C+U*(b+t*V)+V*(a+t*U)+W=_; dsimp only [C]; ring
private theorem dl {s} (p : Fin s → ℝ) (t : ℕ) (a b : ℝ) (f g : Counts s → ℝ) : draw p t (fun z => a*f z+b*g z) = a*draw p t f+b*draw p t g := by
 induction t generalizing f g with
 | zero => rfl
 | succ t ih =>
   simp only [draw, ih, Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring
private theorem gl {s} (p : Fin s → ℝ) (r n : ℕ) (a b : ℝ) (f g : Counts s → ℝ) : gen p r n (fun z => a*f z+b*g z) = a*gen p r n f+b*gen p r n g := by
 induction n generalizing f g with
 | zero => apply dl
 | succ n ih => simp only [gen,dl,ih]
private def wt {s} (k : Fin s) : ℝ := k.val+1
private theorem lb {s} (z : Counts s) : (births z:ℝ) = lin wt z := by simp [births,lin,wt]
private theorem firstD {s} (p w : Fin s → ℝ) (hp : ∑ k,p k=1) (t : ℕ) : draw p t (lin w) = t * ∑ k,p k*w k := by
 change draw p t (fun z => ∑ k, w k * z k) = _
 have q := calcDraw p w 0 hp t 0 1
 simpa [lin] using q
private theorem firstG {s} (p w : Fin s → ℝ) (hp : ∑ k,p k=1) (b n : ℕ) : gen p b n (lin w) = b*(mu p)^n*(∑ k,p k*w k) := by
 induction n generalizing w with
 | zero => simpa [gen] using firstD p w hp b
 | succ n ih =>
   simp only [gen,firstD p _ hp,lb]
   have h := gl p b n (∑ k,p k*w k) 0 (lin wt) (lin wt)
   simp only [zero_mul,add_zero] at h
   simp_rw [mul_comm (lin wt _)]
   rw [h,ih]; change _ * (↑b * mu p ^ n * mu p) = _; rw [pow_succ]; ring
private theorem moment {s} (p u v : Fin s → ℝ) (hp : ∑ k,p k=1) (b n : ℕ) : gen p b n (fun z => lin u z * lin v z) = F (mu p) (fac p) b n*(∑ k,p k*u k)*(∑ k,p k*v k)+(b*(mu p)^n)*(∑ k,p k*(u k*v k)) := by
 induction n generalizing u v with
 | zero => simpa [gen,F,add_comm] using calcDraw p u v hp b 0 0
 | succ n ih =>
   let U := ∑ k,p k*u k
   let V := ∑ k,p k*v k
   let W := ∑ k,p k*(u k*v k)
   have h (z : Counts s) : draw p (births z) (fun x => lin u x * lin v x) = (U*V)*(lin wt z * lin wt z)+(W-U*V)*lin wt z := by
     have e := calcDraw p u v hp (births z) 0 0
     simp only [zero_add,zero_mul,lb] at e
     rw [e]; dsimp only [U,V,W]; ring
   have hw : (∑ k,p k*(wt k*wt k)) = fac p + mu p := by
     unfold fac mu; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; unfold wt; ring
   simp only [gen,h,gl,ih,firstG p _ hp,hw,F,pow_succ]
   change U*V*(F (mu p) (fac p) b n*mu p*mu p + (b*mu p^n)*(fac p+mu p))+(W-U*V)*(b*mu p^n*mu p)=_
   dsimp only [U,V,W]; ring
theorem OMA.solution : type_of% @OMA.S_mo_441035.main := by
 intro s p _ hp r i j n
 have h := moment p (Pi.single i 1) (Pi.single j 1) hp (r.val+1) n
 simp [lin, Pi.single_apply, ite_mul, mul_ite] at h
 by_cases e : i=j
 · subst j
   simpa [mul_comm,mul_left_comm,mul_assoc] using h
 · have ej : ¬j=i := Ne.symm e
   simpa [e,ej,mul_comm,mul_left_comm,mul_assoc] using h
