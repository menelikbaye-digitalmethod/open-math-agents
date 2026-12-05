import OMAReductions.R_oeis_a270928_R1

namespace OMA.R_oeis_a270928_R1_H1_R1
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

private theorem block0 (i : Fin 32) (h : 1+2*i.val ≠ 225) :
    IsRepresentable (1+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(1,1,2), (2,2,2), (2,2,3), (2,3,3), (3,3,3), (1,2,5), (2,4,4), (3,4,4), (2,4,5), (3,4,5), (2,5,5), (3,5,5), (1,5,6), (3,3,7), (1,2,8), (4,5,6), (3,6,6), (5,5,6), (4,5,7), (3,6,7), (5,5,7), (2,7,7), (3,7,7), (2,5,9), (1,7,8), (6,6,7), (5,6,8), (4,7,8), (6,7,7), (5,7,8), (5,6,9), (7,7,7)]
  have cert : ∀ j : Fin 32, 1+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 1+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block1 (i : Fin 32) (h : 65+2*i.val ≠ 225) :
    IsRepresentable (65+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(2,8,9), (5,7,9), (3,7,10), (4,5,11), (2,9,9), (3,9,9), (7,8,8), (3,7,11), (6,7,10), (5,8,10), (7,8,9), (7,7,10), (4,8,11), (5,9,10), (7,9,9), (2,8,12), (7,7,11), (4,6,13), (5,9,11), (3,10,11), (3,9,12), (2,8,13), (5,7,13), (7,10,10), (3,11,11), (6,10,11), (3,9,13), (8,9,11), (7,10,11), (7,9,12), (6,11,11), (9,9,11)]
  have cert : ∀ j : Fin 32, 65+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 65+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block2 (i : Fin 32) (h : 129+2*i.val ≠ 225) :
    IsRepresentable (129+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(6,9,13), (7,11,11), (2,12,12), (3,12,12), (5,9,14), (4,11,13), (6,7,15), (5,11,13), (10,10,11), (3,12,13), (8,11,12), (8,10,13), (7,12,12), (10,11,11), (9,11,12), (9,10,13), (8,11,13), (3,11,15), (11,11,11), (7,11,14), (9,11,13), (6,13,13), (2,9,17), (4,13,14), (7,13,13), (5,13,14), (7,11,15), (2,14,14), (3,14,14), (11,12,12), (10,12,13), (10,11,14)]
  have cert : ∀ j : Fin 32, 129+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 129+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block3 (i : Fin 32) (h : 193+2*i.val ≠ 225) :
    IsRepresentable (193+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(5,13,15), (7,7,18), (8,13,14), (11,12,13), (10,13,13), (7,14,14), (9,13,14), (7,12,16), (8,10,17), (11,13,13), (3,15,15), (11,11,15), (7,14,15), (9,13,15), (5,14,16), (7,12,17), (1,1,1), (9,11,17), (6,13,17), (7,15,15), (4,14,17), (12,13,14), (11,14,14), (7,8,20), (11,12,16), (10,13,16), (2,14,18), (13,13,14), (12,13,15), (11,14,15), (11,13,16), (8,14,17)]
  have cert : ∀ j : Fin 32, 193+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 193+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block4 (i : Fin 32) (h : 257+2*i.val ≠ 225) :
    IsRepresentable (257+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(11,12,17), (10,13,17), (13,13,15), (9,14,17), (11,15,15), (9,13,18), (11,13,17), (6,16,17), (2,17,17), (3,17,17), (9,15,17), (7,15,18), (11,11,19), (5,16,18), (9,13,19), (6,17,17), (13,14,16), (6,15,19), (12,14,17), (11,16,16), (12,13,18), (11,14,18), (10,16,17), (13,15,16), (13,14,17), (12,15,17), (13,13,18), (11,16,17), (11,15,18), (12,13,19), (10,17,17), (13,15,17)]
  have cert : ∀ j : Fin 32, 257+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 257+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block5 (i : Fin 32) (h : 321+2*i.val ≠ 225) :
    IsRepresentable (321+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(10,15,19), (11,13,20), (9,17,18), (11,17,17), (3,17,20), (11,15,19), (10,13,21), (8,17,19), (8,13,22), (6,18,19), (6,17,20), (9,17,19), (7,18,19), (14,16,17), (3,17,21), (13,16,18), (14,14,19), (12,17,18), (12,16,19), (13,14,20), (15,16,17), (14,17,17), (11,16,20), (13,17,18), (13,16,19), (10,17,20), (12,17,19), (12,13,22), (15,17,17), (11,18,19), (15,15,19), (3,20,20)]
  have cert : ∀ j : Fin 32, 321+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 321+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block6 (i : Fin 32) (h : 385+2*i.val ≠ 225) :
    IsRepresentable (385+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(13,17,19), (10,19,19), (8,19,20), (10,17,21), (13,15,21), (8,17,22), (11,19,19), (11,14,23), (7,20,20), (3,20,21), (7,18,22), (2,18,23), (16,17,18), (16,16,19), (11,15,23), (14,18,19), (14,17,20), (3,14,26), (13,18,20), (3,21,21), (17,17,18), (16,17,19), (15,18,19), (15,17,20), (14,19,19), (11,20,20), (14,17,21), (13,19,20), (13,18,21), (17,17,19), (13,17,22), (15,19,19)]
  have cert : ∀ j : Fin 32, 385+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 385+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block7 (i : Fin 32) (h : 449+2*i.val ≠ 225) :
    IsRepresentable (449+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(14,15,23), (15,17,21), (5,20,23), (11,20,21), (11,19,22), (13,19,21), (11,18,23), (2,22,22), (3,22,22), (13,17,23), (10,19,23), (8,20,23), (5,21,23), (11,21,21), (18,18,19), (17,18,20), (16,19,20), (7,22,22), (2,22,23), (16,17,22), (3,21,24), (8,21,23), (14,19,22), (18,19,19), (17,19,20), (17,18,21), (16,19,21), (17,17,22), (7,22,23), (15,19,22), (16,17,23), (15,18,23)]
  have cert : ∀ j : Fin 32, 449+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 449+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block8 (i : Fin 32) (h : 513+2*i.val ≠ 225) :
    IsRepresentable (513+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(19,19,19), (14,19,23), (17,19,21), (13,21,22), (13,20,23), (13,16,26), (17,17,23), (7,23,23), (15,19,23), (13,18,25), (11,18,26), (4,23,24), (12,19,25), (11,22,23), (13,21,23), (7,19,27), (11,20,25), (13,14,28), (13,19,25), (19,20,20), (2,24,24), (18,19,22), (17,20,22), (18,18,23), (11,23,23), (16,20,23), (17,18,24), (16,19,24), (11,17,28), (19,20,21), (19,19,22), (14,22,23)]
  have cert : ∀ j : Fin 32, 513+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 513+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block9 (i : Fin 32) (h : 577+2*i.val ≠ 225) :
    IsRepresentable (577+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(17,21,22), (17,20,23), (8,23,25), (16,21,23), (13,22,24), (14,19,26), (15,22,23), (19,21,21), (13,20,26), (19,19,23), (14,23,23), (17,21,23), (2,25,25), (3,25,25), (2,23,27), (13,23,24), (13,22,25), (15,23,23), (13,21,26), (12,19,28), (14,16,29), (12,23,25), (7,25,25), (10,23,26), (7,23,27), (15,19,27), (8,17,31), (13,23,25), (19,22,22), (5,25,26), (18,22,23), (13,21,27)]
  have cert : ∀ j : Fin 32, 577+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 577+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block10 (i : Fin 32) (h : 641+2*i.val ≠ 225) :
    IsRepresentable (641+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(5,23,28), (17,22,24), (4,13,34), (15,17,29), (16,23,24), (17,20,26), (20,21,23), (19,22,23), (19,21,24), (18,23,23), (19,20,25), (13,16,31), (17,23,24), (17,22,25), (14,23,26), (17,21,26), (21,21,23), (18,19,27), (19,23,23), (13,24,26), (19,21,25), (15,23,26), (17,19,28), (13,22,28), (17,23,25), (16,17,30), (19,19,27), (14,23,27), (17,21,27), (7,25,28), (15,20,29), (13,25,26)]
  have cert : ∀ j : Fin 32, 641+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 641+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block11 (i : Fin 32) (h : 705+2*i.val ≠ 225) :
    IsRepresentable (705+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(11,26,26), (14,21,29), (15,23,27), (15,19,30), (5,26,28), (22,22,23), (7,22,31), (20,23,24), (15,21,29), (19,24,24), (12,23,29), (19,22,26), (13,25,27), (18,23,26), (11,25,28), (9,19,33), (22,23,23), (21,23,24), (5,26,29), (20,23,25), (17,22,28), (19,24,25), (19,23,26), (16,23,28), (19,22,27), (4,23,32), (18,23,27), (23,23,23), (17,25,26), (21,23,25), (1,25,31), (17,23,28)]
  have cert : ∀ j : Fin 32, 705+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 705+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block12 (i : Fin 32) (h : 769+2*i.val ≠ 225) :
    IsRepresentable (769+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(18,21,29), (19,25,25), (17,22,29), (19,23,27), (7,28,28), (16,23,29), (13,26,28), (7,7,39), (8,27,29), (17,25,27), (13,24,30), (17,20,31), (9,27,29), (17,23,29), (14,25,29), (6,28,29), (15,22,31), (17,19,32), (23,24,24), (13,27,28), (22,23,26), (11,28,28), (2,29,29), (3,29,29), (2,27,31), (13,24,31), (19,26,26), (12,27,29), (19,24,28), (20,22,29), (23,24,25), (23,23,26)]
  have cert : ∀ j : Fin 32, 769+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 769+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block13 (i : Fin 32) (h : 833+2*i.val ≠ 225) :
    IsRepresentable (833+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(7,29,29), (22,23,27), (19,22,30), (17,26,28), (21,23,28), (13,25,31), (20,20,31), (19,26,27), (19,25,28), (16,26,29), (23,25,25), (9,18,37), (23,23,27), (18,25,29), (16,24,31), (17,22,32), (17,27,28), (17,26,29), (21,23,29), (17,25,30), (19,27,27), (14,28,29), (19,25,29), (9,28,31), (14,26,31), (11,25,33), (21,21,31), (17,20,34), (15,28,29), (13,28,30), (17,27,29), (15,26,31)]
  have cert : ∀ j : Fin 32, 833+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 833+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block14 (i : Fin 32) (h : 897+2*i.val ≠ 225) :
    IsRepresentable (897+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(13,18,37), (8,29,31), (17,25,31), (23,26,26), (3,29,32), (23,24,28), (12,28,31), (8,23,36), (22,24,29), (6,30,31), (15,29,29), (22,23,30), (20,26,29), (7,29,32), (11,30,30), (19,28,28), (23,26,27), (23,25,28), (3,31,31), (23,24,29), (22,25,29), (20,23,32), (21,26,29), (18,26,31), (10,30,31), (20,27,29), (17,28,30), (21,24,31), (15,23,35), (23,27,27), (19,27,30), (23,25,29)]
  have cert : ∀ j : Fin 32, 897+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 897+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem block15 (i : Fin 32) (h : 961+2*i.val ≠ 225) :
    IsRepresentable (961+2*i.val) := by
  let xs : List (ℕ × ℕ × ℕ) := [(16,29,30), (16,28,31), (18,29,29), (21,27,29), (18,27,31), (23,23,31), (5,30,33), (21,25,31), (17,29,30), (17,28,31), (15,21,37), (19,29,29), (11,31,31), (19,27,31), (8,31,32), (16,29,31), (14,29,32), (3,32,32), (9,31,32), (19,25,33), (18,23,35), (5,31,33), (15,30,31), (24,26,29), (23,28,28), (5,29,35), (23,26,30), (22,28,29), (24,24,31), (19,23,35), (22,26,31), (4,27,37)]
  have cert : ∀ j : Fin 32, 961+2*j.val ≠ 225 → let w := xs.getD j.val (1,1,1);
      let x := w.1; let y := w.2.1; let z := w.2.2
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
      x*(x-1)/2+y*(y-1)/2+z*(z-1)/2 = 961+2*j.val := by decide +kernel
  exact ⟨_,_,_,cert i h⟩

private theorem bounded (n : ℕ) (hb : n < 1024) (hp : n%2=1) (hne : n ≠ 225) : IsRepresentable n := by
  let i : Fin 32 := ⟨(n/2)%32,by omega⟩
  have hx : n = (n/64)*64+1+2*i.val := by dsimp [i]; omega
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
def H1 : Prop := ∀ n : ℕ, 1024 ≤ n → n%4=1 →
    (∃ q ∈ (4*(n-1)+1).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*(n-1)+1))) →
    (∀ p ∈ ([3,5,7,11,13] : List ℕ), ∃ q ∈ (4*(n-p*(p-1)/2)+1).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*(n-p*(p-1)/2)+1))) →
    ∃ p : ℕ, p.Prime ∧ p*(p-1)/2 ≤ n ∧
      ∀ q ∈ (4*(n-p*(p-1)/2)+1).primeFactors, q%4=3 → Even (padicValNat q (4*(n-p*(p-1)/2)+1))

/-- A prime index with a two-square remainder in this residue class. -/
def H2 : Prop := ∀ n : ℕ, 1024 ≤ n → n%4=3 →
    (∃ q ∈ (4*(n-1)+1).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*(n-1)+1))) →
    (∀ p ∈ ([3,5,7,11,13] : List ℕ), ∃ q ∈ (4*(n-p*(p-1)/2)+1).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*(n-p*(p-1)/2)+1))) →
    ∃ p : ℕ, p.Prime ∧ p*(p-1)/2 ≤ n ∧
      ∀ q ∈ (4*(n-p*(p-1)/2)+1).primeFactors, q%4=3 → Even (padicValNat q (4*(n-p*(p-1)/2)+1))

theorem main : H1 → H2 → OMA.R_oeis_a270928_R1.H1 := by
  intro h1 h2 n hn par ne
  have hp : n%2=1 := Nat.odd_iff.mp par
  by_cases small : n<1024
  · exact bounded _ small hp (by omega)
  by_cases two : ∀ q ∈ (4*(n-1)+1).primeFactors, q%4=3 → Even (padicValNat q (4*(n-1)+1))
  · exact represent n 2 Nat.prime_two (by omega) two
  · push Not at two
    by_cases extra : ∃ p ∈ ([3,5,7,11,13] : List ℕ), ∀ q ∈ (4*(n-p*(p-1)/2)+1).primeFactors, q%4=3 → Even (padicValNat q (4*(n-p*(p-1)/2)+1))
    · obtain ⟨p,pm,good⟩ := extra
      have facts : ∀ p ∈ ([3,5,7,11,13] : List ℕ), p.Prime ∧ p*(p-1)/2 ≤ 1024 := by decide +kernel
      exact represent n p (facts p pm).1 (by have := (facts p pm).2; omega) good
    · push Not at extra
      have obs := extra
      by_cases r : n%4=1
      · obtain ⟨p,pp,le,good⟩ := h1 n (by omega) r two obs
        exact represent n p pp le good
      · obtain ⟨p,pp,le,good⟩ := h2 n (by omega) (by omega) two obs
        exact represent n p pp le good

end OMA.R_oeis_a270928_R1_H1_R1
