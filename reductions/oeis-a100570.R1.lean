import OMAStatements.S_oeis_a100570

namespace OMA.R_oeis_a100570_R1

private theorem sound {n k p : ℕ} (h : decide (let q := (n-k^2)/p; Nat.Prime p ∧ q.Prime ∧ n = k^2+p*q) = true) : (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  simp only [decide_eq_true_eq] at h
  exact ⟨k,p,_,h⟩

private theorem bad {n : ℕ} (hn : n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ)) : ¬ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  have bound : n ≤ 657 := by
    simp at hn
    omega
  have noPair : ∀ k p : Fin 26, decide (let q := (n-k.val^2)/p.val; Nat.Prime p.val ∧ q.Prime ∧ n = k.val^2+p.val*q) = false := by
    simp at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have ordered (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
      (eqn : n = k^2+p*q) : False := by
    have hp0 := hp.pos
    have hmul := Nat.mul_le_mul_left p le
    have ks : k < 26 := by nlinarith only [eqn,bound,Nat.zero_le (p*q)]
    have ps : p < 26 := by nlinarith only [eqn,bound,hmul,Nat.zero_le (k^2)]
    have div : (n-k^2)/p = q := by simp [eqn,Nat.mul_div_cancel_left _ hp0]
    have yes : decide (let q := (n-k^2)/p; Nat.Prime p ∧ q.Prime ∧ n = k^2+p*q) = true := by
      apply decide_eq_true
      dsimp only
      rw [div]
      exact ⟨hp,hq,eqn⟩
    exact Bool.noConfusion (yes.symm.trans (noPair ⟨k,ks⟩ ⟨p,ps⟩))
  rintro ⟨k,p,q,hp,hq,eqn⟩
  rcases le_total p q with h|h
  · exact ordered k p q hp hq h eqn
  · exact ordered k q p hq hp h (by simpa [Nat.mul_comm] using eqn)

private theorem block0 (i : Fin 32) : let n := 0+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(0,0), (0,0), (0,0), (0,0), (0,2), (1,2), (0,2), (1,2), (2,2), (0,3), (0,2), (1,2), (0,0), (2,3), (0,2), (0,3), (1,3), (0,0), (2,2), (2,3), (4,2), (0,3), (0,2), (1,2), (3,3), (0,5), (0,2), (1,2), (0,0), (2,5), (2,2), (3,2)]
  have cert : ∀ j : Fin 32, let n := 0+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block1 (i : Fin 32) : let n := 32+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(0,0), (0,3), (0,2), (0,5), (1,5), (2,3), (0,2), (0,3), (1,3), (4,5), (2,2), (2,3), (3,5), (6,3), (0,2), (1,2), (3,3), (0,7), (1,7), (0,3), (1,3), (2,7), (4,2), (0,5), (1,5), (0,3), (0,2), (1,2), (3,3), (2,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 32+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block2 (i : Fin 32) : let n := 64+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,5), (0,5), (1,5), (3,2), (8,2), (0,3), (1,3), (3,2), (0,0), (2,3), (0,2), (1,2), (5,3), (0,7), (1,7), (8,3), (5,5), (2,7), (0,2), (1,2), (7,5), (0,5), (0,2), (0,3), (1,3), (2,5), (2,2), (0,7), (1,7), (0,3), (0,2), (0,5)]
  have cert : ∀ j : Fin 32, let n := 64+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block3 (i : Fin 32) : let n := 96+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,5), (2,3), (2,2), (2,5), (3,7), (4,5), (3,3), (3,2), (3,5), (6,3), (0,2), (1,2), (0,0), (4,3), (2,2), (0,3), (1,3), (6,7), (7,5), (0,5), (1,5), (0,0), (0,2), (0,7), (1,7), (0,11), (0,2), (0,3), (1,3), (2,11), (2,2), (2,3)]
  have cert : ∀ j : Fin 32, let n := 96+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block4 (i : Fin 32) : let n := 128+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,7), (0,3), (1,3), (3,2), (3,3), (0,7), (0,2), (1,2), (5,3), (2,7), (2,2), (4,3), (5,5), (0,3), (0,2), (0,11), (1,11), (0,5), (0,2), (1,2), (5,3), (2,5), (2,2), (3,2), (3,11), (12,3), (3,5), (0,5), (1,5), (4,3), (0,2), (0,3)]
  have cert : ∀ j : Fin 32, let n := 128+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block5 (i : Fin 32) : let n := 160+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,3), (0,7), (1,7), (2,3), (3,5), (2,7), (0,2), (1,2), (3,3), (0,13), (1,13), (4,5), (7,3), (2,13), (4,2), (3,2), (9,5), (0,3), (0,2), (1,2), (5,5), (2,3), (2,2), (0,3), (1,3), (0,5), (1,5), (0,11), (1,11), (2,5), (7,3), (2,11)]
  have cert : ∀ j : Fin 32, let n := 160+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block6 (i : Fin 32) : let n := 192+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,3), (4,3), (0,2), (1,2), (3,11), (6,7), (2,2), (4,3), (9,7), (0,3), (0,2), (0,7), (1,7), (0,5), (0,2), (1,2), (5,3), (0,11), (1,11), (3,2), (3,7), (0,3), (0,2), (0,5), (1,5), (0,7), (0,2), (0,3), (1,3), (0,13), (1,13), (2,3)]
  have cert : ∀ j : Fin 32, let n := 192+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block7 (i : Fin 32) : let n := 224+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,5), (2,13), (0,2), (1,2), (3,3), (4,3), (2,2), (4,5), (7,3), (4,7), (4,2), (0,5), (1,5), (0,3), (1,3), (2,5), (5,5), (2,3), (4,2), (5,2), (3,5), (6,11), (3,3), (0,13), (1,13), (0,3), (1,3), (2,13), (7,7), (0,11), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 224+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block8 (i : Fin 32) : let n := 256+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,13), (2,11), (2,2), (0,7), (1,7), (10,7), (0,2), (1,2), (7,5), (0,5), (1,5), (0,3), (1,3), (2,5), (4,2), (2,3), (5,13), (6,3), (0,2), (1,2), (3,3), (8,3), (0,2), (1,2), (11,3), (4,5), (2,2), (3,2), (5,7), (6,3), (7,3), (0,7)]
  have cert : ∀ j : Fin 32, let n := 256+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block9 (i : Fin 32) : let n := 288+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,7), (0,17), (1,17), (0,3), (1,3), (2,17), (4,2), (0,5), (1,5), (0,0), (0,2), (0,13), (1,13), (0,7), (0,2), (0,3), (1,3), (0,5), (1,5), (2,3), (3,13), (0,3), (1,3), (3,2), (3,3), (2,3), (0,2), (1,2), (5,3), (4,7), (2,2), (0,11)]
  have cert : ∀ j : Fin 32, let n := 288+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block10 (i : Fin 32) : let n := 320+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,11), (0,3), (1,3), (0,17), (1,17), (2,3), (0,2), (0,3), (1,3), (0,7), (1,7), (2,3), (3,17), (2,7), (0,2), (0,5), (1,5), (4,3), (2,2), (0,3), (1,3), (0,11), (1,11), (2,3), (3,5), (2,11), (0,2), (1,2), (3,3), (10,3), (2,2), (4,5)]
  have cert : ∀ j : Fin 32, let n := 320+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block11 (i : Fin 32) : let n := 352+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(5,3), (8,17), (5,7), (0,5), (1,5), (4,11), (0,2), (1,2), (5,5), (0,19), (0,2), (1,2), (3,5), (0,5), (1,5), (3,2), (7,11), (2,5), (3,19), (0,7), (1,7), (8,3), (3,5), (2,7), (7,3), (0,13), (1,13), (9,2), (3,7), (0,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 352+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block12 (i : Fin 32) : let n := 384+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,5), (2,3), (0,2), (1,2), (7,3), (10,17), (2,2), (0,17), (1,17), (0,3), (0,2), (0,5), (1,5), (2,3), (0,2), (1,2), (3,17), (6,5), (2,2), (0,13), (1,13), (8,11), (5,3), (0,11), (1,11), (4,3), (4,2), (0,3), (1,3), (0,7), (1,7), (0,5)]
  have cert : ∀ j : Fin 32, let n := 384+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block13 (i : Fin 32) : let n := 416+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,5), (0,3), (1,3), (2,5), (3,3), (2,3), (0,2), (1,2), (3,5), (8,19), (2,2), (0,7), (1,7), (4,7), (6,2), (2,7), (5,11), (4,3), (6,2), (7,2), (3,7), (0,19), (1,19), (6,13), (5,5), (2,19), (5,3), (4,7), (7,5), (0,5), (0,2), (0,3)]
  have cert : ∀ j : Fin 32, let n := 416+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block14 (i : Fin 32) : let n := 448+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,3), (2,5), (2,2), (0,11), (1,11), (0,3), (0,2), (1,2), (3,3), (2,3), (0,2), (1,2), (3,11), (4,5), (2,2), (3,2), (7,5), (10,5), (0,2), (1,2), (13,13), (0,7), (1,7), (0,3), (1,3), (0,11), (1,11), (2,3), (5,11), (2,11), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 448+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block15 (i : Fin 32) : let n := 480+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,3), (0,13), (0,2), (1,2), (9,13), (0,5), (1,5), (3,2), (9,11), (0,3), (1,3), (3,2), (9,3), (0,17), (1,17), (7,2), (5,3), (0,7), (1,7), (12,5), (7,11), (0,3), (0,2), (1,2), (13,5), (0,5), (1,5), (5,2), (9,7), (2,5), (3,3), (0,7)]
  have cert : ∀ j : Fin 32, let n := 480+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block16 (i : Fin 32) : let n := 512+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,7), (4,7), (0,2), (0,5), (1,5), (0,11), (1,11), (0,3), (1,3), (2,11), (5,7), (2,3), (3,5), (6,3), (0,2), (0,17), (1,17), (0,23), (1,23), (2,17), (9,11), (0,13), (1,13), (0,5), (1,5), (0,3), (0,2), (1,2), (5,5), (2,3), (0,2), (0,3)]
  have cert : ∀ j : Fin 32, let n := 512+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block17 (i : Fin 32) : let n := 544+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,3), (0,5), (1,5), (2,3), (11,7), (2,5), (6,2), (0,19), (1,19), (0,7), (0,2), (1,2), (17,3), (2,7), (2,2), (0,13), (1,13), (4,5), (0,2), (1,2), (7,5), (0,5), (0,2), (1,2), (3,13), (2,5), (2,2), (3,2), (11,11), (0,3), (1,3), (3,2)]
  have cert : ∀ j : Fin 32, let n := 544+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block18 (i : Fin 32) : let n := 576+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(5,19), (2,3), (4,2), (0,3), (1,3), (0,7), (1,7), (0,11), (1,11), (2,7), (0,2), (1,2), (3,3), (0,19), (1,19), (0,3), (1,3), (2,19), (7,5), (2,3), (9,5), (0,3), (1,3), (4,11), (3,3), (2,3), (4,2), (7,2), (5,3), (4,19), (3,3), (4,3)]
  have cert : ∀ j : Fin 32, let n := 576+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block19 (i : Fin 32) : let n := 608+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(5,11), (6,3), (9,23), (0,13), (1,13), (4,3), (0,2), (1,2), (5,3), (6,7), (2,2), (6,11), (3,13), (16,5), (0,2), (0,7), (1,7), (6,19), (0,2), (1,2), (7,3), (0,17), (1,17), (3,2), (3,7), (0,3), (0,2), (0,5), (1,5), (2,3), (2,2), (2,5)]
  have cert : ∀ j : Fin 32, let n := 608+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block20 (i : Fin 32) : let n := 640+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,3), (12,7), (3,3), (3,2), (3,5), (4,17), (7,3), (5,2), (5,7), (0,11), (1,11), (4,5), (15,7), (2,11), (5,17), (0,5), (1,5), (0,0), (3,11), (2,5), (5,5), (8,3), (0,2), (1,2), (3,5), (4,11), (2,2), (0,23), (1,23), (0,3), (1,3), (0,11)]
  have cert : ∀ j : Fin 32, let n := 640+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block21 (i : Fin 32) : let n := 672+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,11), (2,3), (0,2), (1,2), (3,23), (12,13), (2,2), (0,7), (1,7), (0,3), (1,3), (2,7), (7,5), (0,5), (1,5), (0,3), (1,3), (0,13), (1,13), (2,3), (5,23), (2,13), (0,2), (0,5), (1,5), (0,17), (0,2), (0,3), (1,3), (2,17), (2,2), (0,19)]
  have cert : ∀ j : Fin 32, let n := 672+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block22 (i : Fin 32) : let n := 704+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,19), (4,13), (0,2), (0,7), (1,7), (12,5), (2,2), (2,7), (3,19), (0,23), (1,23), (3,2), (3,7), (0,3), (0,2), (1,2), (5,5), (0,7), (1,7), (0,3), (1,3), (2,7), (3,3), (2,3), (5,19), (4,23), (3,7), (0,17), (1,17), (4,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 704+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block23 (i : Fin 32) : let n := 736+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,3), (0,11), (1,11), (4,3), (3,17), (2,11), (5,3), (3,2), (7,5), (0,5), (0,2), (1,2), (5,3), (0,7), (1,7), (8,3), (7,19), (0,3), (1,3), (0,5), (1,5), (2,3), (0,2), (1,2), (9,7), (4,5), (2,2), (0,7), (1,7), (4,7), (0,2), (0,13)]
  have cert : ∀ j : Fin 32, let n := 736+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block24 (i : Fin 32) : let n := 768+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,13), (4,3), (2,2), (0,3), (1,3), (6,11), (4,2), (2,3), (3,13), (8,23), (0,2), (0,19), (1,19), (0,11), (1,11), (2,19), (9,19), (0,5), (1,5), (3,2), (3,19), (0,3), (1,3), (0,7), (1,7), (0,13), (0,2), (1,2), (5,3), (2,13), (2,2), (0,17)]
  have cert : ∀ j : Fin 32, let n := 768+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block25 (i : Fin 32) : let n := 800+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,17), (4,5), (0,2), (0,11), (1,11), (4,3), (2,2), (0,3), (1,3), (4,13), (4,2), (2,3), (3,11), (0,3), (1,3), (0,5), (1,5), (0,19), (0,2), (1,2), (7,3), (2,19), (2,2), (4,3), (3,5), (6,3), (3,19), (3,2), (5,11), (4,3), (6,2), (0,3)]
  have cert : ∀ j : Fin 32, let n := 800+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block26 (i : Fin 32) : let n := 832+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,3), (4,19), (4,2), (0,5), (1,5), (10,11), (0,2), (1,2), (3,3), (0,29), (0,2), (0,3), (1,3), (2,29), (2,2), (2,3), (7,17), (0,3), (1,3), (0,23), (1,23), (2,3), (4,2), (2,23), (5,3), (4,29), (3,3), (4,3), (3,23), (12,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 832+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block27 (i : Fin 32) : let n := 864+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,5), (0,5), (0,2), (1,2), (5,3), (0,11), (1,11), (0,13), (1,13), (2,11), (3,5), (2,13), (5,23), (6,29), (0,2), (0,3), (1,3), (4,5), (2,2), (2,3), (7,5), (4,11), (0,2), (1,2), (3,3), (0,7), (1,7), (5,2), (7,3), (0,19), (1,19), (0,5)]
  have cert : ∀ j : Fin 32, let n := 864+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block28 (i : Fin 32) : let n := 896+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,5), (2,19), (0,2), (0,29), (1,29), (0,17), (1,17), (2,29), (3,5), (0,5), (1,5), (3,2), (3,29), (2,5), (3,17), (4,5), (9,3), (0,11), (0,2), (1,2), (9,5), (0,7), (1,7), (9,2), (5,5), (0,3), (0,2), (0,13), (1,13), (2,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 896+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block29 (i : Fin 32) : let n := 928+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,3), (4,11), (2,2), (3,2), (3,13), (0,3), (0,2), (1,2), (11,5), (2,3), (2,2), (0,3), (1,3), (6,5), (3,3), (0,23), (1,23), (14,7), (5,3), (2,23), (3,3), (0,13), (1,13), (0,3), (1,3), (2,13), (7,5), (0,5), (1,5), (6,3), (0,2), (0,7)]
  have cert : ∀ j : Fin 32, let n := 928+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block30 (i : Fin 32) : let n := 960+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,7), (0,31), (1,31), (2,7), (3,5), (0,5), (1,5), (3,2), (3,7), (2,5), (3,31), (4,5), (7,13), (0,7), (0,2), (1,2), (5,3), (2,7), (2,2), (0,11), (1,11), (4,5), (0,2), (1,2), (5,7), (0,5), (1,5), (6,3), (3,11), (0,23), (1,23), (3,2)]
  have cert : ∀ j : Fin 32, let n := 960+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block31 (i : Fin 32) : let n := 992+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,23), (0,3), (1,3), (0,5), (1,5), (2,3), (0,2), (1,2), (7,3), (4,5), (2,2), (0,17), (1,17), (4,23), (0,2), (0,19), (1,19), (4,3), (2,2), (0,3), (1,3), (8,13), (4,2), (2,3), (3,19), (10,7), (0,2), (1,2), (3,3), (6,5), (2,2), (4,19)]
  have cert : ∀ j : Fin 32, let n := 992+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem smallCases (n : ℕ) (hb : n < 1024) : n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let i : Fin 32 := ⟨n%32, by omega⟩
  have h : n = (n/32)*32+i.val := by dsimp [i]; omega
  generalize he : n/32 = b at h
  have : b < 32 := by omega
  interval_cases b <;> rw [h] <;> first
    | exact block0 i
    | exact block1 i
    | exact block2 i
    | exact block3 i
    | exact block4 i
    | exact block5 i
    | exact block6 i
    | exact block7 i
    | exact block8 i
    | exact block9 i
    | exact block10 i
    | exact block11 i
    | exact block12 i
    | exact block13 i
    | exact block14 i
    | exact block15 i
    | exact block16 i
    | exact block17 i
    | exact block18 i
    | exact block19 i
    | exact block20 i
    | exact block21 i
    | exact block22 i
    | exact block23 i
    | exact block24 i
    | exact block25 i
    | exact block26 i
    | exact block27 i
    | exact block28 i
    | exact block29 i
    | exact block30 i
    | exact block31 i

/-- Even inputs still needing an odd-prime product after the factor-two case. -/
def H1 : Prop := ∀ n : ℕ, 1024 ≤ n → n % 2 = 0 →
  (¬ ∃ k q : ℕ, q.Prime ∧ n = k^2+2*q) → ∃ k p q : ℕ,
    p.Prime ∧ q.Prime ∧ n = k^2+p*q

/-- Odd inputs still needing an odd-prime product after the factor-two case. -/
def H2 : Prop := ∀ n : ℕ, 1024 ≤ n → n % 2 = 1 →
  (¬ ∃ k q : ℕ, q.Prime ∧ n = k^2+2*q) → ∃ k p q : ℕ,
    p.Prime ∧ q.Prime ∧ n = k^2+p*q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100570.main := by
  intro h1 h2
  ext n
  change (0 < n ∧ ¬ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q)) ↔ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ)
  constructor
  · rintro ⟨pos,neg⟩
    by_cases small : n < 1024
    · rcases smallCases n small with z|ex|rep
      · omega
      · exact ex
      · exact (neg rep).elim
    · exfalso
      apply neg
      by_cases special : ∃ k q : ℕ, q.Prime ∧ n = k^2+2*q
      · obtain ⟨k,q,hq,e⟩ := special
        exact ⟨k,2,q,Nat.prime_two,hq,e⟩
      · by_cases parity : n % 2 = 0
        · exact h1 n (by omega) parity special
        · exact h2 n (by omega) (by omega) special
  · intro hn
    refine ⟨?_,bad hn⟩
    simp at hn
    omega

end OMA.R_oeis_a100570_R1
