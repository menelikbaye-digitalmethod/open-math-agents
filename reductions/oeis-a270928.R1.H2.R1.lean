import OMAReductions.R_oeis_a270928_R1

namespace OMA.R_oeis_a270928_R1_H2_R1
open OMA.S_oeis_a270928

/- With one prime index fixed, the two remaining triangular numbers are
equivalent to two squares representing 4m+1. Recover their indices by
halving the sum and the difference of two square roots. -/
private theorem liftPair (m u v : ℕ) (le : v ≤ u) (eqn : 4*m+1=u^2+v^2) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x*(x-1)/2+y*(y-1)/2=m := by
  have opposite : (u+v)%2=1 := by
    have h := congrArg (fun n : ℕ => n%2) eqn
    change (4*m+1)%2=(u^2+v^2)%2 at h
    rw [Nat.add_mod (u^2), Nat.pow_mod u, Nat.pow_mod v] at h
    have hu := Nat.mod_lt u (by decide : 0<2)
    have hv := Nat.mod_lt v (by decide : 0<2)
    have leftSide : (4*m+1)%2=1 := by omega
    rw [leftSide] at h
    rw [Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one u with a|a <;> rcases Nat.mod_two_eq_zero_or_one v with b|b <;> first | simpa [a,b] using h.symm | norm_num [a,b] at h | norm_num [a,b]
  let x := (u-v+1)/2
  let y := (u+v+1)/2
  have h1 : 2*x+v=u+1 := by dsimp [x]; omega
  have h2 : 2*y=u+v+1 := by dsimp [y]; omega
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have tx : x*(x-1)%2=0 := by
    have h := Nat.even_mul_pred_self x
    exact Nat.even_iff.mp h
  have ty : y*(y-1)%2=0 := Nat.even_iff.mp (Nat.even_mul_pred_self y)
  refine ⟨x,y,hx,by omega,?_⟩
  have sx : x-1+1=x := by omega
  have sy : y-1+1=y := by omega
  have e1 : 2*(x*(x-1)/2) = x*(x-1) := by omega
  have e2 : 2*(y*(y-1)/2) = y*(y-1) := by omega
  have h3 : x+y=u+1 := by omega
  have h4 : x+v=y := by omega
  have sq1 := congrArg (fun a : ℕ => a^2) h3
  have sq2 := congrArg (fun a : ℕ => a^2) h4
  change (x+y)^2=(u+1)^2 at sq1
  change (x+v)^2=y^2 at sq2
  nlinarith [congrArg (fun a : ℕ => a*x) sx, congrArg (fun a : ℕ => a*y) sy,
    congrArg (fun a : ℕ => a*v) h4, congrArg (fun a : ℕ => a*x) h4,
    congrArg (fun a : ℕ => a*y) h4]

private theorem represent (n p : ℕ) (hp : p.Prime) (le : p*(p-1)/2 ≤ n)
    (good : ∀ q ∈ (4*(n-p*(p-1)/2)+1).primeFactors, q%4=3 →
      Even (padicValNat q (4*(n-p*(p-1)/2)+1))) : IsRepresentable n := by
  obtain ⟨u,v,hs⟩ := Nat.eq_sq_add_sq_iff.mpr good
  have pair : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x*(x-1)/2+y*(y-1)/2=n-p*(p-1)/2 := by
    rcases le_total v u with h|h
    · exact liftPair _ _ _ h hs
    · exact liftPair _ _ _ h (by simpa [add_comm] using hs)
  obtain ⟨x,y,hx,hxy,he⟩ := pair
  by_cases px : p ≤ x
  · exact ⟨p,x,y,hp.pos,px,hxy,Or.inl hp,by omega⟩
  · by_cases py : p ≤ y
    · exact ⟨x,p,y,hx,by omega,py,Or.inr (Or.inl hp),by omega⟩
    · exact ⟨x,y,p,hx,hxy,by omega,Or.inr (Or.inr hp),by omega⟩

private theorem block0 (i : Fin 32) (h : 0+2*i.val ≠ 0) :
    IsRepresentable (0+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(1,1,1), (1,2,2), (1,2,3), (1,3,3), (2,2,4), (2,3,4), (3,3,4), (2,3,5), (3,3,5), (1,3,6), (1,5,5), (4,4,5), (3,4,6), (4,5,5), (3,5,6), (5,5,5), (2,5,7), (3,5,7), (1,6,7), (1,5,8), (5,6,6), (4,6,7), (4,5,8), (5,6,7), (4,7,7), (2,7,8), (5,7,7), (3,6,9), (5,5,9), (2,7,9), (3,7,9), (2,4,11)]
  have cert : ∀ j : Fin 32, 0+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 0+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block1 (i : Fin 32) (h : 64+2*i.val ≠ 0) :
    IsRepresentable (64+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(6,7,8), (5,8,8), (3,5,11), (7,7,8), (6,7,9), (5,8,9), (5,7,10), (7,7,9), (5,6,11), (5,9,9), (3,9,10), (5,7,11), (2,7,12), (3,7,12), (2,9,11), (7,8,10), (3,6,13), (6,8,11), (5,10,10), (7,9,10), (7,8,11), (6,9,11), (7,7,12), (5,10,11), (7,9,11), (3,10,12), (4,11,11), (4,7,14), (5,11,11), (2,11,12), (3,11,12), (3,10,13)]
  have cert : ∀ j : Fin 32, 64+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 64+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block2 (i : Fin 32) (h : 128+2*i.val ≠ 0) :
    IsRepresentable (128+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(8,10,11), (3,9,14), (7,10,12), (8,8,13), (9,10,11), (8,11,11), (7,8,14), (7,11,12), (7,10,13), (9,11,11), (6,11,13), (9,9,13), (4,11,14), (7,11,13), (1,13,13), (2,12,14), (3,12,14), (4,13,13), (1,8,17), (10,11,12), (10,10,13), (2,13,14), (8,12,13), (8,11,14), (11,11,12), (10,11,13), (9,12,13), (9,11,14), (8,13,13), (3,13,15), (11,11,13), (7,13,14)]
  have cert : ∀ j : Fin 32, 128+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 128+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block3 (i : Fin 32) (h : 192+2*i.val ≠ 0) :
    IsRepresentable (192+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(9,13,13), (3,11,17), (9,11,15), (6,13,15), (8,9,17), (7,10,17), (7,13,15), (5,14,15), (5,13,16), (12,12,13), (11,12,14), (10,13,14), (1,10,19), (5,11,18), (5,15,15), (12,13,13), (11,13,14), (11,12,15), (10,13,15), (11,11,16), (7,14,16), (13,13,13), (10,11,17), (11,13,15), (7,12,18), (8,13,17), (3,15,17), (7,15,16), (7,14,17), (5,16,16), (7,13,18), (5,14,18)]
  have cert : ∀ j : Fin 32, 192+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 192+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block4 (i : Fin 32) (h : 256+2*i.val ≠ 0) :
    IsRepresentable (256+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(6,15,17), (7,12,19), (13,14,14), (7,15,17), (12,13,16), (11,14,16), (12,12,17), (7,13,19), (10,14,17), (13,14,15), (13,13,16), (4,17,17), (11,15,16), (11,14,17), (8,16,17), (10,15,17), (13,15,15), (2,17,18), (13,13,17), (7,16,18), (11,15,17), (9,14,19), (8,17,17), (7,14,20), (6,17,18), (6,16,19), (9,17,17), (7,17,18), (9,15,19), (8,11,22), (5,18,18), (13,16,16)]
  have cert : ∀ j : Fin 32, 256+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 256+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block5 (i : Fin 32) (h : 320+2*i.val ≠ 0) :
    IsRepresentable (320+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(5,16,20), (12,16,17), (1,18,19), (1,17,20), (11,16,18), (4,18,19), (14,15,17), (13,16,17), (13,15,18), (12,17,17), (13,14,19), (12,15,19), (11,17,18), (15,15,17), (4,19,19), (13,17,17), (10,17,19), (13,15,19), (11,14,21), (1,15,23), (9,18,19), (11,17,19), (7,18,20), (13,13,21), (2,17,22), (8,19,19), (7,16,22), (8,17,21), (16,16,17), (9,19,19), (14,17,18), (14,16,19)]
  have cert : ∀ j : Fin 32, 320+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 320+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block6 (i : Fin 32) (h : 384+2*i.val ≠ 0) :
    IsRepresentable (384+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(13,18,18), (11,13,23), (13,16,20), (12,18,19), (16,17,17), (15,17,18), (15,16,19), (14,17,19), (13,14,22), (13,18,19), (13,17,20), (10,19,20), (17,17,17), (5,20,21), (15,17,19), (13,15,22), (11,19,20), (11,18,21), (13,19,19), (11,17,22), (13,17,21), (10,19,21), (11,16,23), (5,21,21), (13,13,24), (10,17,23), (11,19,21), (9,19,22), (8,17,24), (17,18,18), (16,18,19), (16,17,20)]
  have cert : ∀ j : Fin 32, 384+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 384+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block7 (i : Fin 32) (h : 448+2*i.val ≠ 0) :
    IsRepresentable (448+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(9,17,24), (7,18,24), (14,19,20), (2,18,25), (13,13,25), (13,20,20), (17,18,19), (16,19,19), (14,16,23), (15,19,20), (12,19,22), (2,14,28), (14,19,21), (13,16,24), (11,20,22), (17,19,19), (13,19,22), (17,17,21), (13,18,23), (15,19,21), (10,20,23), (12,19,23), (10,19,24), (15,17,23), (11,21,22), (13,21,21), (5,20,25), (13,19,23), (7,15,28), (1,23,23), (10,21,23), (3,22,24)]
  have cert : ∀ j : Fin 32, 448+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 448+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block8 (i : Fin 32) (h : 512+2*i.val ≠ 0) :
    IsRepresentable (512+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(8,22,23), (18,19,20), (17,20,20), (11,21,23), (17,18,22), (16,19,22), (8,19,26), (16,18,23), (7,22,24), (2,23,24), (19,19,20), (18,19,21), (17,20,21), (17,19,22), (13,22,22), (17,18,23), (16,19,23), (9,10,31), (15,20,23), (12,22,23), (19,19,21), (14,21,23), (17,21,21), (9,19,27), (17,19,23), (13,22,23), (13,21,24), (15,17,26), (15,21,23), (11,20,26), (12,23,23), (10,23,24)]
  have cert : ∀ j : Fin 32, 512+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 512+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block9 (i : Fin 32) (h : 576+2*i.val ≠ 0) :
    IsRepresentable (576+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(15,19,25), (1,23,26), (12,17,28), (13,18,27), (13,23,23), (11,22,25), (13,21,25), (11,21,26), (19,20,22), (10,19,28), (18,20,23), (17,22,22), (18,19,24), (17,20,24), (16,22,23), (8,23,26), (11,23,25), (5,25,25), (19,21,22), (19,20,23), (18,21,23), (19,19,24), (17,22,23), (17,21,24), (18,19,25), (16,23,23), (3,25,26), (13,24,24), (17,19,26), (19,21,23), (12,15,31), (2,22,29)]
  have cert : ∀ j : Fin 32, 576+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 576+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block10 (i : Fin 32) (h : 640+2*i.val ≠ 0) :
    IsRepresentable (640+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(17,18,27), (17,23,23), (14,23,25), (17,21,25), (7,24,27), (17,17,28), (2,25,27), (13,24,25), (13,23,26), (15,23,25), (5,26,26), (16,17,29), (11,22,28), (13,21,28), (14,19,29), (12,23,27), (7,25,27), (20,22,23), (10,23,28), (19,22,24), (11,25,26), (18,23,24), (13,19,30), (19,20,26), (17,24,24), (15,16,31), (17,22,26), (21,22,23), (20,23,23), (16,23,26), (19,23,24), (19,22,25)]
  have cert : ∀ j : Fin 32, 640+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 640+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block11 (i : Fin 32) (h : 704+2*i.val ≠ 0) :
    IsRepresentable (704+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(17,20,28), (18,23,25), (1,13,36), (8,24,29), (17,24,25), (17,23,26), (21,23,23), (17,22,27), (19,19,28), (14,23,28), (19,23,25), (16,19,30), (13,26,26), (2,27,28), (19,21,27), (8,25,29), (17,25,25), (3,25,30), (17,23,27), (15,22,29), (13,22,30), (6,26,29), (19,19,29), (7,27,28), (17,21,29), (13,26,27), (13,25,28), (11,26,28), (22,23,24), (12,22,31), (15,23,29), (5,28,28)]
  have cert : ∀ j : Fin 32, 704+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 704+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block12 (i : Fin 32) (h : 768+2*i.val ≠ 0) :
    IsRepresentable (768+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(20,23,26), (5,26,30), (19,24,26), (13,22,31), (10,26,29), (7,27,29), (13,27,27), (23,23,24), (22,23,25), (17,26,26), (21,23,26), (17,24,28), (13,18,34), (20,23,27), (19,25,26), (19,24,27), (5,26,31), (19,23,28), (11,23,32), (23,23,25), (19,22,29), (10,25,31), (17,26,27), (21,23,27), (19,21,30), (17,24,29), (9,28,29), (19,25,27), (17,23,30), (21,21,29), (18,21,31), (19,23,29)]
  have cert : ∀ j : Fin 32, 768+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 768+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block13 (i : Fin 32) (h : 832+2*i.val ≠ 0) :
    IsRepresentable (832+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(17,22,31), (13,28,28), (15,26,29), (17,27,27), (8,29,29), (17,25,29), (3,29,30), (19,21,31), (14,27,29), (12,28,29), (9,27,31), (23,24,26), (6,29,30), (6,28,31), (11,21,35), (22,23,28), (13,27,30), (5,20,37), (22,22,29), (15,25,31), (20,24,29), (19,26,28), (11,26,32), (23,25,26), (23,24,27), (19,24,30), (23,23,28), (10,29,30), (10,28,31), (22,23,29), (17,28,28), (18,24,31)]
  have cert : ∀ j : Fin 32, 832+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 832+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block14 (i : Fin 32) (h : 896+2*i.val ≠ 0) :
    IsRepresentable (896+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(20,25,29), (21,23,30), (19,27,28), (19,26,29), (23,25,27), (19,25,30), (20,23,31), (18,27,29), (23,23,29), (12,23,35), (21,25,29), (18,25,31), (17,28,29), (17,27,30), (15,18,37), (17,26,31), (19,27,29), (1,31,31), (16,29,29), (14,28,31), (19,25,31), (9,29,32), (5,31,31), (19,21,34), (5,29,33), (15,29,30), (17,29,29), (17,23,34), (17,27,31), (18,19,36), (23,26,28), (24,24,29)]
  have cert : ∀ j : Fin 32, 896+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 896+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block15 (i : Fin 32) (h : 960+2*i.val ≠ 0) :
    IsRepresentable (960+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(7,28,34), (22,26,29), (23,24,30), (12,30,31), (12,29,32), (9,29,33), (22,24,31), (20,28,29), (15,29,31), (13,30,31), (20,26,31), (23,27,28), (23,26,29), (11,30,32), (22,27,29), (13,27,34), (19,26,32), (21,28,29), (22,25,31), (13,26,35), (21,26,31), (20,29,29), (20,23,34), (25,25,29), (13,31,31), (23,27,29), (19,29,30), (19,28,31), (11,31,32), (23,25,31), (16,30,31), (21,29,29)]
  have cert : ∀ j : Fin 32, 960+2*j.val ≠ 0 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 960+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem bounded (n : ℕ) (hb : n < 1024) (hp : n%2=0) (hne : n ≠ 0) : IsRepresentable n := by
  let i : Fin 32 := ⟨(n/2)%32,by omega⟩
  have hx : n = (n/64)*64+0+2*i.val := by dsimp [i]; omega
  generalize he : n/64=b at hx
  have hb' : b < 16 := by omega
  interval_cases b <;> rw [hx] at hne ⊢
  · exact block0 i hne
  · exact block1 i hne
  · exact block2 i hne
  · exact block3 i hne
  · exact block4 i hne
  · exact block5 i hne
  · exact block6 i hne
  · exact block7 i hne
  · exact block8 i hne
  · exact block9 i hne
  · exact block10 i hne
  · exact block11 i hne
  · exact block12 i hne
  · exact block13 i hne
  · exact block14 i hne
  · exact block15 i hne

/-- A prime index with a two-square remainder in this residue class. -/
def H1 : Prop := ∀ n : ℕ, 1024 ≤ n → n%4=0 →
    (∃ q ∈ (4*(n-1)+1).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*(n-1)+1))) →
    ∃ p : ℕ, p.Prime ∧ p*(p-1)/2 ≤ n ∧
      ∀ q ∈ (4*(n-p*(p-1)/2)+1).primeFactors, q%4=3 → Even (padicValNat q (4*(n-p*(p-1)/2)+1))

/-- A prime index with a two-square remainder in this residue class. -/
def H2 : Prop := ∀ n : ℕ, 1024 ≤ n → n%4=2 →
    (∃ q ∈ (4*(n-1)+1).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*(n-1)+1))) →
    ∃ p : ℕ, p.Prime ∧ p*(p-1)/2 ≤ n ∧
      ∀ q ∈ (4*(n-p*(p-1)/2)+1).primeFactors, q%4=3 → Even (padicValNat q (4*(n-p*(p-1)/2)+1))

theorem main : H1 → H2 → OMA.R_oeis_a270928_R1.H2 := by
  intro h1 h2 n hn par
  have hp : n%2=0 := Nat.even_iff.mp par
  by_cases small : n<1024
  · exact bounded _ small hp (by omega)
  by_cases two : ∀ q ∈ (4*(n-1)+1).primeFactors, q%4=3 → Even (padicValNat q (4*(n-1)+1))
  · exact represent n 2 Nat.prime_two (by omega) two
  · push Not at two
    by_cases r : n%4=0
    · obtain ⟨p,pp,le,good⟩ := h1 n (by omega) r two
      exact represent n p pp le good
    · obtain ⟨p,pp,le,good⟩ := h2 n (by omega) (by omega) two
      exact represent n p pp le good

end OMA.R_oeis_a270928_R1_H2_R1
