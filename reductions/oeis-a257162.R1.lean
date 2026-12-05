import OMAStatements.S_oeis_a257162

namespace OMA.R_oeis_a257162_R1
open OMA.S_oeis_a257162

private theorem triangularShift (r z : ℕ) :
    (r+2*z)*((r+2*z)-1)/2 = r*(r-1)/2 + z*(2*(r+z)-1) := by
  have eqn : (r+2*z)*((r+2*z)-1) = r*(r-1)+(z*(2*(r+z)-1))*2 := by
    cases r with
    | zero => simp; ring
    | succ r =>
      rw [show r+1+2*z-1 = r+2*z by omega, show 2*(r+1+z)-1 = 2*r+2*z+1 by omega]
      simp only [Nat.succ_sub_one]
      ring
  rw [eqn, Nat.add_mul_div_right _ _ (by decide)]

/-- On each class modulo twice the polygonal order, the floor has an exact
integer formula with the division confined to the fixed representative. -/
private theorem shift (i r q : ℕ) (hi : 0 < i) :
    polygonal i (r+2*(i*q))/i =
      polygonal i r/i + ((i-2)*q*(2*(r+i*q)-1)+2*q) := by
  unfold polygonal
  rw [triangularShift]
  rw [show (i-2)*(r*(r-1)/2+(i*q)*(2*(r+i*q)-1))+(r+2*(i*q)) =
       ((i-2)*(r*(r-1)/2)+r)+((i-2)*q*(2*(r+i*q)-1)+2*q)*i by ring]
  exact Nat.add_mul_div_right _ _ hi

private theorem block0 (t : Fin 32) :
    ∃ a b c : ℕ, 0+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,2), (0,0,3), (0,2,3), (0,0,4), (0,2,4), (0,3,4), (0,0,5), (0,2,5), (0,3,5), (2,3,5), (0,0,6), (0,2,6), (0,3,6), (0,5,5), (0,4,6), (0,0,7), (0,2,7), (0,3,7), (0,7,4), (0,4,7), (0,0,8), (0,2,8), (0,3,8), (0,8,4), (0,4,8), (0,7,6), (0,0,9), (0,2,9), (0,3,9), (2,3,9), (0,4,9)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      0+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block1 (t : Fin 32) :
    ∃ a b c : ℕ, 32+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,6,8), (0,0,10), (0,2,10), (0,3,10), (0,7,8), (0,4,10), (0,6,9), (0,11,2), (0,0,11), (0,2,11), (0,3,11), (2,3,11), (0,4,11), (0,11,5), (0,9,8), (0,5,11), (0,0,12), (0,2,12), (0,3,12), (0,6,11), (0,4,12), (0,8,10), (0,11,7), (0,5,12), (0,13,3), (0,0,13), (0,2,13), (0,3,13), (0,8,11), (0,4,13), (0,12,7), (0,7,12)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      32+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block2 (t : Fin 32) :
    ∃ a b c : ℕ, 64+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,5,13), (0,9,11), (2,9,11), (0,0,14), (0,2,14), (0,3,14), (0,13,7), (0,4,14), (0,7,13), (0,9,12), (0,5,14), (0,13,8), (0,15,4), (0,0,15), (0,2,15), (0,3,15), (2,3,15), (0,4,15), (0,7,14), (0,15,6), (0,5,15), (2,5,15), (0,11,12), (0,8,14), (0,0,16), (0,2,16), (0,3,16), (2,3,16), (0,4,16), (0,15,8), (0,12,12), (0,5,16)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      64+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block3 (t : Fin 32) :
    ∃ a b c : ℕ, 96+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,14,10), (0,8,15), (0,10,14), (0,0,17), (0,2,17), (0,3,17), (0,9,15), (0,4,17), (0,17,6), (0,11,14), (0,5,17), (0,18,3), (0,8,16), (0,16,9), (0,6,17), (0,0,18), (0,2,18), (0,3,18), (0,7,17), (0,4,18), (0,18,6), (0,19,0), (0,5,18), (0,8,17), (0,14,13), (0,13,14), (0,6,18), (0,12,15), (0,0,19), (0,2,19), (0,3,19), (2,3,19)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      96+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block4 (t : Fin 32) :
    ∃ a b c : ℕ, 128+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,4,19), (0,15,13), (0,10,17), (0,5,19), (0,18,9), (0,17,11), (0,12,16), (0,6,19), (0,9,18), (0,11,17), (0,0,20), (0,2,20), (0,3,20), (0,17,12), (0,4,20), (0,21,0), (0,8,19), (0,5,20), (0,20,7), (0,21,4), (2,21,4), (0,6,20), (0,17,13), (0,14,16), (2,14,16), (0,0,21), (0,2,21), (0,3,21), (2,3,21), (0,4,21), (0,8,20), (0,16,15)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      128+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block5 (t : Fin 32) :
    ∃ a b c : ℕ, 160+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,5,21), (0,22,4), (0,11,19), (0,9,20), (0,6,21), (0,13,18), (2,13,18), (3,13,18), (0,0,22), (0,2,22), (0,3,22), (0,15,17), (0,4,22), (0,8,21), (0,14,18), (0,5,22), (0,11,20), (2,11,20), (0,9,21), (0,6,22), (2,6,22), (0,16,17), (0,18,15), (0,7,22), (0,0,23), (0,2,23), (0,3,23), (0,14,19), (0,4,23), (0,24,2), (0,22,10), (0,5,23)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      160+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block6 (t : Fin 32) :
    ∃ a b c : ℕ, 192+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,13,20), (0,9,22), (0,19,15), (0,6,23), (0,15,19), (0,20,14), (2,20,14), (0,7,23), (0,0,24), (0,2,24), (0,3,24), (2,3,24), (0,4,24), (0,19,16), (0,11,22), (0,5,24), (0,25,4), (0,9,23), (0,15,20), (0,6,24), (0,23,11), (2,23,11), (0,12,22), (0,7,24), (0,14,21), (0,0,25), (0,2,25), (0,3,25), (0,8,24), (0,4,25), (0,11,23), (0,26,3)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      192+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block7 (t : Fin 32) :
    ∃ a b c : ℕ, 224+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,5,25), (0,9,24), (2,9,24), (3,9,24), (0,6,25), (0,18,19), (0,12,23), (0,10,24), (0,7,25), (2,7,25), (0,22,15), (0,0,26), (0,2,26), (0,3,26), (0,11,24), (0,4,26), (0,15,22), (0,19,19), (0,5,26), (0,18,20), (0,25,11), (0,22,16), (0,6,26), (0,14,23), (0,10,25), (0,23,15), (0,7,26), (2,7,26), (0,25,12), (2,25,12), (0,0,27), (0,2,27)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      224+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block8 (t : Fin 32) :
    ∃ a b c : ℕ, 256+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,3,27), (0,28,2), (0,4,27), (0,27,8), (0,9,26), (0,5,27), (2,5,27), (0,12,25), (2,12,25), (0,6,27), (0,10,26), (0,21,19), (0,20,20), (0,7,27), (0,19,21), (0,13,25), (0,15,24), (0,11,26), (0,0,28), (0,2,28), (0,3,28), (0,17,23), (0,4,28), (0,9,27), (0,14,25), (0,5,28), (0,16,24), (0,20,21), (2,20,21), (0,6,28), (0,27,12), (0,24,17)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      256+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block9 (t : Fin 32) :
    ∃ a b c : ℕ, 288+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,26,14), (0,7,28), (2,7,28), (0,29,7), (0,11,27), (0,17,24), (0,0,29), (0,2,29), (0,3,29), (0,30,3), (0,4,29), (0,9,28), (0,12,27), (0,5,29), (0,29,9), (0,25,17), (0,28,12), (0,6,29), (0,30,6), (0,15,26), (0,13,27), (0,7,29), (0,17,25), (0,21,22), (0,11,28), (0,28,13), (0,8,29), (0,0,30), (0,2,30), (0,3,30), (2,3,30), (0,4,30)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      288+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block10 (t : Fin 32) :
    ∃ a b c : ℕ, 320+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,12,28), (2,12,28), (0,5,30), (0,28,14), (2,28,14), (0,10,29), (0,6,30), (0,21,23), (0,13,28), (2,13,28), (0,7,30), (0,31,7), (0,11,29), (0,28,15), (0,19,25), (0,8,30), (0,0,31), (0,2,31), (0,3,31), (2,3,31), (0,4,31), (0,22,23), (0,25,20), (0,5,31), (0,28,16), (0,26,19), (0,10,30), (0,6,31), (0,13,29), (0,27,18), (2,27,18), (0,7,31)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      320+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block11 (t : Fin 32) :
    ∃ a b c : ℕ, 352+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,19,26), (0,11,30), (2,11,30), (0,28,17), (0,8,31), (0,14,29), (0,0,32), (0,2,32), (0,3,32), (0,9,31), (0,4,32), (0,29,16), (0,33,5), (0,5,32), (0,15,29), (0,10,31), (0,33,6), (0,6,32), (2,6,32), (0,19,27), (0,23,24), (0,7,32), (0,11,31), (2,11,31), (0,16,29), (2,16,29), (0,8,32), (0,18,28), (0,28,19), (0,0,33), (0,2,33), (0,3,33)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      352+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block12 (t : Fin 32) :
    ∃ a b c : ℕ, 384+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,20,27), (0,4,33), (0,29,18), (0,15,30), (0,5,33), (0,10,32), (0,13,31), (0,19,28), (0,6,33), (0,32,13), (0,28,20), (0,34,7), (0,7,33), (0,16,30), (2,16,30), (0,14,31), (0,34,8), (0,8,33), (0,35,0), (0,31,16), (0,12,32), (0,0,34), (0,2,34), (0,3,34), (0,15,31), (0,4,34), (2,4,34), (0,19,29), (0,5,34), (0,29,20), (0,31,17), (2,31,17)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      384+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block13 (t : Fin 32) :
    ∃ a b c : ℕ, 416+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,6,34), (0,21,28), (0,16,31), (0,11,33), (0,7,34), (0,14,32), (0,27,23), (0,24,26), (0,20,29), (0,8,34), (0,23,27), (0,12,33), (0,29,21), (0,17,31), (0,0,35), (0,2,35), (0,3,35), (0,30,20), (0,4,35), (0,13,33), (0,10,34), (0,5,35), (0,26,25), (0,25,26), (0,16,32), (0,6,35), (0,24,27), (0,11,34), (0,14,33), (0,7,35), (0,23,28), (0,32,18)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      416+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block14 (t : Fin 32) :
    ∃ a b c : ℕ, 448+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,30,21), (2,30,21), (0,8,35), (0,12,34), (0,37,3), (0,15,33), (0,37,4), (0,0,36), (0,2,36), (0,3,36), (0,21,30), (0,4,36), (0,32,19), (0,10,35), (0,5,36), (0,16,33), (2,16,33), (3,16,33), (0,6,36), (0,34,16), (0,11,35), (0,35,14), (0,7,36), (0,37,8), (0,22,30), (0,27,26), (0,17,33), (0,8,36), (0,12,35), (0,15,34), (0,25,28), (0,21,31)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      448+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block15 (t : Fin 32) :
    ∃ a b c : ℕ, 480+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,9,36), (0,0,37), (0,2,37), (0,3,37), (0,13,35), (0,4,37), (0,10,36), (0,16,34), (0,5,37), (0,32,21), (0,34,18), (0,28,26), (0,6,37), (0,11,36), (2,11,36), (0,26,28), (0,7,37), (2,7,37), (0,17,34), (0,31,23), (0,39,0), (0,8,37), (0,15,35), (0,24,30), (0,32,22), (2,32,22), (0,9,37), (0,0,38), (0,2,38), (0,3,38), (0,18,34), (0,4,38)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      480+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block16 (t : Fin 32) :
    ∃ a b c : ℕ, 512+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,10,37), (0,35,18), (0,5,38), (0,22,32), (0,39,7), (0,34,20), (0,6,38), (0,11,37), (0,32,23), (0,39,8), (0,7,38), (0,17,35), (0,21,33), (0,33,22), (0,35,19), (0,8,38), (0,40,3), (0,29,27), (0,23,32), (2,23,32), (0,9,38), (0,39,10), (0,0,39), (0,2,39), (0,3,39), (0,16,36), (0,4,39), (2,4,39), (0,25,31), (0,5,39), (0,38,14), (2,38,14)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      512+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block17 (t : Fin 32) :
    ∃ a b c : ℕ, 544+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,14,37), (0,6,39), (0,24,32), (0,19,35), (0,17,36), (0,7,39), (0,28,29), (2,28,29), (0,38,15), (0,12,38), (0,8,39), (0,35,21), (2,35,21), (0,26,31), (2,26,31), (0,9,39), (0,18,36), (0,13,38), (0,0,40), (0,2,40), (0,3,40), (0,10,39), (0,4,40), (0,39,14), (2,39,14), (0,5,40), (0,14,38), (0,28,30), (0,11,39), (0,6,40), (0,17,37), (2,17,37)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      544+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block18 (t : Fin 32) :
    ∃ a b c : ℕ, 576+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(3,17,37), (0,7,40), (2,7,40), (0,15,38), (0,12,39), (0,42,0), (0,8,40), (0,40,13), (2,40,13), (0,20,36), (0,18,37), (0,9,40), (0,13,39), (0,16,38), (0,29,30), (0,0,41), (0,2,41), (0,3,41), (0,36,22), (0,4,41), (0,27,32), (0,14,39), (0,5,41), (0,38,19), (0,11,40), (0,41,12), (0,6,41), (0,37,21), (2,37,21), (3,37,21), (0,7,41), (2,7,41)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      576+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block19 (t : Fin 32) :
    ∃ a b c : ℕ, 608+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,12,40), (0,25,34), (0,30,30), (0,8,41), (0,18,38), (0,38,20), (0,28,32), (2,28,32), (0,9,41), (2,9,41), (0,24,35), (0,27,33), (0,41,14), (0,0,42), (0,2,42), (0,3,42), (0,19,38), (0,4,42), (0,26,34), (0,17,39), (0,5,42), (0,11,41), (0,31,30), (0,30,31), (0,6,42), (0,29,32), (0,15,40), (2,15,40), (0,7,42), (0,12,41), (0,22,37), (0,18,39)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      608+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block20 (t : Fin 32) :
    ∃ a b c : ℕ, 640+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,44,3), (0,8,42), (0,43,10), (0,24,36), (0,16,40), (0,13,41), (0,9,42), (2,9,42), (0,42,14), (0,43,11), (0,21,38), (0,0,43), (0,2,43), (0,3,43), (0,14,41), (0,4,43), (0,29,33), (0,43,12), (0,5,43), (0,11,42), (2,11,42), (0,28,34), (0,6,43), (0,15,41), (0,20,39), (0,44,9), (0,7,43), (0,12,42), (0,27,35), (0,24,37), (2,24,37), (0,8,43)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      640+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block21 (t : Fin 32) :
    ∃ a b c : ℕ, 672+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,32,31), (0,16,41), (0,45,5), (0,13,42), (0,9,43), (0,21,39), (0,44,11), (0,19,40), (0,29,34), (2,29,34), (0,0,44), (0,2,44), (0,3,44), (0,25,37), (0,4,44), (2,4,44), (0,45,8), (0,5,44), (2,5,44), (0,22,39), (0,20,40), (0,6,44), (0,32,32), (0,24,38), (0,18,41), (0,7,44), (0,46,2), (0,46,3), (0,30,34), (0,46,4), (0,8,44), (0,16,42)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      672+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block22 (t : Fin 32) :
    ∃ a b c : ℕ, 704+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,37,27), (0,13,43), (0,23,39), (0,9,44), (0,19,41), (2,19,41), (0,38,26), (0,25,38), (2,25,38), (0,0,45), (0,2,45), (0,3,45), (2,3,45), (0,4,45), (0,46,8), (0,22,40), (0,5,45), (0,20,41), (0,24,39), (0,15,43), (0,6,45), (0,30,35), (0,18,42), (2,18,42), (0,7,45), (0,38,27), (0,29,36), (2,29,36), (0,47,4), (0,8,45), (0,21,41), (0,39,26)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      704+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block23 (t : Fin 32) :
    ∃ a b c : ℕ, 736+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,13,44), (0,28,37), (0,9,45), (0,47,6), (2,47,6), (0,32,34), (2,32,34), (0,40,25), (0,10,45), (0,0,46), (0,2,46), (0,3,46), (0,22,41), (0,4,46), (0,24,40), (0,11,45), (0,5,46), (0,41,24), (0,15,44), (0,26,39), (0,6,46), (2,6,46), (3,6,46), (0,12,45), (0,7,46), (0,40,26), (0,33,34), (0,23,41), (0,16,44), (0,8,46), (0,25,40), (0,13,45)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      736+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block24 (t : Fin 32) :
    ∃ a b c : ℕ, 768+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,19,43), (0,38,29), (0,9,46), (0,48,6), (0,27,39), (2,27,39), (0,39,28), (0,17,44), (0,10,46), (0,43,22), (0,0,47), (0,2,47), (0,3,47), (0,20,43), (0,4,47), (0,11,46), (0,34,34), (0,5,47), (0,37,31), (0,18,44), (0,41,26), (0,6,47), (0,28,39), (0,12,46), (0,49,0), (0,7,47), (0,21,43), (0,16,45), (0,31,37), (2,31,37), (0,8,47), (0,13,46)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      768+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block25 (t : Fin 32) :
    ∃ a b c : ℕ, 800+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,27,40), (2,27,40), (0,30,38), (0,9,47), (2,9,47), (0,45,20), (0,17,45), (0,35,34), (0,14,46), (0,10,47), (2,10,47), (0,38,31), (0,0,48), (0,2,48), (0,3,48), (0,39,30), (0,4,48), (0,15,46), (0,18,45), (0,5,48), (0,40,29), (0,46,19), (0,31,38), (0,6,48), (0,12,47), (0,21,44), (0,43,25), (0,7,48), (2,7,48), (0,27,41), (0,19,45), (0,36,34)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      800+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block26 (t : Fin 32) :
    ∃ a b c : ℕ, 832+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,8,48), (0,38,32), (0,34,36), (0,42,27), (0,39,31), (0,9,48), (0,17,46), (0,22,44), (0,49,12), (0,14,47), (0,26,42), (0,10,48), (0,43,26), (2,43,26), (0,50,8), (0,0,49), (0,2,49), (0,3,49), (0,11,48), (0,4,49), (0,47,19), (2,47,19), (0,5,49), (0,25,43), (0,21,45), (0,30,40), (0,6,49), (0,27,42), (0,16,47), (2,16,47), (0,7,49), (0,43,27)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      832+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block27 (t : Fin 32) :
    ∃ a b c : ℕ, 864+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,33,38), (0,46,22), (0,13,48), (0,8,49), (0,41,30), (0,49,15), (0,22,45), (0,17,47), (0,9,49), (0,44,26), (0,51,7), (0,14,48), (2,14,48), (0,28,42), (0,10,49), (0,51,8), (0,37,35), (0,36,36), (0,0,50), (0,2,50), (0,3,50), (0,11,49), (0,4,50), (2,4,50), (0,21,46), (0,5,50), (2,5,50), (0,33,39), (0,44,27), (0,6,50), (0,16,48), (0,19,47)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      864+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block28 (t : Fin 32) :
    ∃ a b c : ℕ, 896+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,29,42), (0,7,50), (0,32,40), (0,52,5), (2,52,5), (0,13,49), (0,8,50), (0,26,44), (2,26,44), (0,17,48), (0,31,41), (0,9,50), (0,20,47), (0,35,38), (0,14,49), (0,41,32), (0,44,28), (0,10,50), (0,46,25), (0,51,13), (0,30,42), (0,18,48), (0,0,51), (0,2,51), (0,3,51), (0,21,47), (0,4,51), (2,4,51), (0,43,30), (0,5,51), (0,29,43), (0,32,41)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      896+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block29 (t : Fin 32) :
    ∃ a b c : ℕ, 928+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,12,50), (0,6,51), (0,38,36), (0,37,37), (0,44,29), (0,7,51), (0,26,45), (0,22,47), (0,13,50), (2,13,50), (0,8,51), (0,42,32), (0,17,49), (0,34,40), (0,20,48), (0,9,51), (0,48,23), (0,14,50), (0,30,43), (2,30,43), (0,33,41), (0,10,51), (0,23,47), (0,27,45), (0,18,49), (0,44,30), (0,0,52), (0,2,52), (0,3,52), (0,29,44), (0,4,52), (0,52,14)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      928+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block30 (t : Fin 32) :
    ∃ a b c : ℕ, 960+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,36,39), (0,5,52), (0,42,33), (0,47,26), (0,12,51), (0,6,52), (0,24,47), (0,43,32), (2,43,32), (0,7,52), (0,34,41), (0,46,28), (0,13,51), (2,13,51), (0,8,52), (0,17,50), (0,49,23), (0,20,49), (0,33,42), (0,9,52), (0,52,16), (0,14,51), (0,25,47), (0,27,46), (0,23,48), (0,10,52), (0,42,34), (0,18,50), (0,29,45), (2,29,45), (0,15,51), (0,0,53)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      960+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem block31 (t : Fin 32) :
    ∃ a b c : ℕ, 992+t.val = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let xs : List (ℕ × ℕ × ℕ) := [(0,2,53), (0,3,53), (0,53,14), (0,4,53), (0,44,32), (0,31,44), (0,5,53), (0,19,50), (0,12,52), (0,28,46), (0,6,53), (0,45,31), (0,22,49), (2,22,49), (0,7,53), (0,39,38), (0,13,52), (0,38,39), (0,55,6), (0,8,53), (0,20,50), (2,20,50), (0,43,34), (0,53,16), (0,9,53), (0,14,52), (0,32,44), (0,23,49), (0,29,46), (2,29,46), (0,10,53), (0,18,51)]
  have cert : ∀ u : Fin 32, let w := xs.getD u.val (0,0,0);
      992+u.val = polygonal 5 w.1/5+polygonal 6 w.2.1/6+polygonal 7 w.2.2/7 := by decide +kernel
  exact ⟨_,_,_,cert t⟩

private theorem smallCases (n : ℕ) (hn : n < 1024) :
    ∃ a b c : ℕ, n = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7 := by
  let t : Fin 32 := ⟨n%32,by omega⟩
  have hx : n = (n/32)*32+t.val := by dsimp [t]; omega
  generalize he : n/32 = b at hx
  have hb : b < 32 := by omega
  interval_cases b <;> rw [hx]
  · exact block0 t
  · exact block1 t
  · exact block2 t
  · exact block3 t
  · exact block4 t
  · exact block5 t
  · exact block6 t
  · exact block7 t
  · exact block8 t
  · exact block9 t
  · exact block10 t
  · exact block11 t
  · exact block12 t
  · exact block13 t
  · exact block14 t
  · exact block15 t
  · exact block16 t
  · exact block17 t
  · exact block18 t
  · exact block19 t
  · exact block20 t
  · exact block21 t
  · exact block22 t
  · exact block23 t
  · exact block24 t
  · exact block25 t
  · exact block26 t
  · exact block27 t
  · exact block28 t
  · exact block29 t
  · exact block30 t
  · exact block31 t

/-- Universality of the particular orders beyond the certified interval. -/
def H1 : Prop := ∀ n : ℕ, 1024 ≤ n → ∃ a b c : ℕ,
    n = polygonal 5 a/5+polygonal 6 b/6+polygonal 7 c/7

/-- Eventual representation by the residue-class quadratics for sorted orders. -/
def H2 : Prop := ∀ i j k : ℕ, 3 ≤ i → i ≤ j → j ≤ k →
    let F (s r q : ℕ) := polygonal s r/s + ((s-2)*q*(2*(r+s*q)-1)+2*q)
    ∀ᶠ n : ℕ in Filter.atTop, ∃ a b c x y z : ℕ,
      a < 2*i ∧ b < 2*j ∧ c < 2*k ∧ n = F i a x+F j b y+F k c z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257162.main := by
  intro h1 h2
  constructor
  · intro n
    by_cases h : n < 1024
    · exact smallCases n h
    · exact h1 n (by omega)
  · have sorted (i j k : ℕ) (hi : 3 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
        ∀ᶠ n : ℕ in Filter.atTop, ∃ a b c : ℕ,
          n = polygonal i a/i+polygonal j b/j+polygonal k c/k := by
      filter_upwards [h2 i j k hi hij hjk] with n hn
      obtain ⟨a,b,c,x,y,z,_,_,_,h⟩ := hn
      exact ⟨a+2*(i*x),b+2*(j*y),c+2*(k*z),by rw [shift i a x (by omega),shift j b y (by omega),shift k c z (by omega)]; exact h⟩
    intro i j k hi hj hk
    rcases le_total i j with ij|ji
    · by_cases jk : j ≤ k
      · exact sorted i j k hi ij jk
      · by_cases ik : i ≤ k
        · filter_upwards [sorted i k j hi ik (by omega)] with n hn
          obtain ⟨a,c,b,h⟩ := hn
          exact ⟨a,b,c,by omega⟩
        · filter_upwards [sorted k i j hk (by omega) ij] with n hn
          obtain ⟨c,a,b,h⟩ := hn
          exact ⟨a,b,c,by omega⟩
    · by_cases ik : i ≤ k
      · filter_upwards [sorted j i k hj ji ik] with n hn
        obtain ⟨b,a,c,h⟩ := hn
        exact ⟨a,b,c,by omega⟩
      · by_cases jk : j ≤ k
        · filter_upwards [sorted j k i hj jk (by omega)] with n hn
          obtain ⟨b,c,a,h⟩ := hn
          exact ⟨a,b,c,by omega⟩
        · filter_upwards [sorted k j i hk (by omega) ji] with n hn
          obtain ⟨c,b,a,h⟩ := hn
          exact ⟨a,b,c,by omega⟩

end OMA.R_oeis_a257162_R1
