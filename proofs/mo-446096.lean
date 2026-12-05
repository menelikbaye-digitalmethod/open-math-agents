import OMAStatements.S_mo_446096
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_446096.main := by
 intro p hp
 constructor
 · intro A B _ _ q hq inj φ ψ d e hd he
   let t := fun x => d x - e x
   have h (x : A) : (p:A)*t x = φ x - ψ x := by rw [hd, he]; dsimp [t]; ring
   constructor
   · intro x y
     change q (t (x+y)) = q (t x) + q (t y)
     rw [← map_add]; apply congrArg q; apply inj
     change (p:A)*t (x+y) = p*(t x+t y)
     rw [mul_add, h, h, h, map_add, map_add]; ring
   · intro x y
     have H : t (x*y) = φ x*t y + ψ y*t x := by
       apply inj
       change (p:A)*t (x*y) = p*(φ x*t y + ψ y*t x)
       calc
        _ = φ x * φ y - ψ x * ψ y := by rw [h, map_mul, map_mul]
        _ = φ x * ((p:A)*t y) + ψ y * ((p:A)*t x) := by rw [h,h]; ring
        _ = _ := by ring
     change q (t (x*y)) = _
     rw [H, map_add, map_mul, map_mul, hd, he]
     simp [hq, t]
 · intro δ h ha
   have h1 := h 1
   simp only [one_pow] at h1
   have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
   have hz : δ 1 = 0 := by rcases mul_eq_zero.mp (show (p:ℤ)*δ 1 = 0 by linarith) with a|a <;> omega
   have h2 := ha 1 1
   norm_num at h2
   rw [hz] at h2
   have H := h 2
   have hpow : (2:ℤ)^1 < 2^p := pow_lt_pow_right₀ (by norm_num) hp.one_lt
   norm_num at hpow
   rw [h2] at H
   simp at H
   omega
