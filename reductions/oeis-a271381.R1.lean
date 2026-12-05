import OMAStatements.S_oeis_a271381

namespace OMA.R_oeis_a271381_R1
open OMA.S_oeis_a271381

private theorem inside (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) (h : q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2) : q ∈ ((Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter (fun q => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2)) := by
  apply Finset.mem_filter.mpr
  refine ⟨?_,h⟩
  simp only [Finset.mem_product,Finset.mem_range]
  have bound (z e : ℕ) (he : e≠0) : z≤z^e := by
    rcases Nat.eq_zero_or_pos z with hz|hz
    · rw [hz]; exact Nat.zero_le _
    · exact le_self_pow (by omega) he
  have eqn := h.1
  have h0 := bound q.1 2 (by decide)
  have h1 := bound q.2.1 2 (by decide)
  have h2 := bound q.2.2.1 3 (by decide)
  have h3 := bound q.2.2.2 3 (by decide)
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem arithmeticRep (n x y : ℕ) (xy : x≤y) (le : x^3+y^3 ≤ n)
    (par : (n-(x^3+y^3))%4 ≠ 2)
    (vals : ∀ p ∈ (n-(x^3+y^3)).primeFactors, p%4=3 → Even (padicValNat p (n-(x^3+y^3)))) :
    0 < a n := by
  obtain ⟨u,v,eqn⟩ := Nat.eq_sq_add_sq_iff.mpr vals
  have parity : 2 ∣ u*v := by
    by_contra bad
    have hu : u%2=1 := by
      rcases Nat.mod_two_eq_zero_or_one u with h|h
      · exact False.elim (bad (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
      · exact h
    have hv : v%2=1 := by
      rcases Nat.mod_two_eq_zero_or_one v with h|h
      · exact False.elim (bad (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _))
      · exact h
    have oddSq (t : ℕ) (ht : t%2=1) : t^2%4=1 := by
      rw [Nat.pow_mod]
      rcases (by omega : t%4=1 ∨ t%4=3) with h|h <;> rw [h] <;> decide
    exact par (by rw [eqn,Nat.add_mod,oddSq u hu,oddSq v hv])
  apply Finset.card_pos.mpr
  rcases le_total u v with h|h
  · exact ⟨(u,v,x,y),inside _ _ ⟨by dsimp; omega,parity,h,xy⟩⟩
  · exact ⟨(v,u,x,y),inside _ _ ⟨by dsimp; omega,by simpa [mul_comm] using parity,h,xy⟩⟩

private theorem block0 (j : Fin 16) : let n := 0+j.val
    (n≠23 → 0<a n) ∧ (a n=1 → n ∈ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let first : List (ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0), (0,0,0,1), (0,0,1,1), (0,1,1,1), (0,2,0,0), (0,2,0,1), (0,2,1,1), (1,2,1,1), (0,0,0,2), (0,0,1,2), (0,1,1,2), (0,3,1,1), (0,2,0,2), (0,2,1,2), (1,2,1,2), (2,3,1,1)]
  let second : List (ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0), (0,1,0,0), (0,1,0,1), (0,1,1,1), (0,2,0,0), (1,2,0,0), (1,2,0,1), (1,2,1,1), (2,2,0,0), (0,1,0,2), (0,3,0,1), (0,3,1,1), (0,2,0,2), (1,2,0,2), (2,3,0,1), (2,3,1,1)]
  let valid := fun (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2
  have cert : ∀ t : Fin 16, let n := 0+t.val; let x := first.getD t.val (0,0,0,0); let y := second.getD t.val (0,0,0,0)
      (n≠23 → valid n x) ∧ (n ∉ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ) → valid n x ∧ valid n y ∧ x≠y) := by decide +kernel
  constructor
  · intro hn
    exact Finset.card_pos.mpr ⟨_,inside _ _ ((cert j).1 hn)⟩
  · intro count
    by_contra hn
    obtain ⟨hx,hy,diff⟩ := (cert j).2 hn
    have big : 1<a (0+j.val) := Finset.one_lt_card.mpr ⟨_,inside _ _ hx,_,inside _ _ hy,diff⟩
    omega

private theorem block1 (j : Fin 16) : let n := 16+j.val
    (n≠23 → 0<a n) ∧ (a n=1 → n ∈ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let first : List (ℕ × ℕ × ℕ × ℕ) := [(0,0,2,2), (0,1,2,2), (0,3,1,2), (1,4,1,1), (0,2,2,2), (1,2,2,2), (2,3,1,2), (0,0,0,0), (0,4,0,2), (0,3,2,2), (0,5,0,1), (0,0,0,3), (0,0,1,3), (0,1,1,3), (2,5,0,1), (0,2,0,3)]
  let second : List (ℕ × ℕ × ℕ × ℕ) := [(0,4,0,0), (0,3,0,2), (0,4,1,1), (1,4,1,1), (2,4,0,0), (2,3,0,2), (2,4,1,1), (0,0,0,0), (2,2,2,2), (0,4,1,2), (1,4,1,2), (0,5,1,1), (0,1,0,3), (2,3,2,2), (2,5,0,1), (2,5,1,1)]
  let valid := fun (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2
  have cert : ∀ t : Fin 16, let n := 16+t.val; let x := first.getD t.val (0,0,0,0); let y := second.getD t.val (0,0,0,0)
      (n≠23 → valid n x) ∧ (n ∉ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ) → valid n x ∧ valid n y ∧ x≠y) := by decide +kernel
  constructor
  · intro hn
    exact Finset.card_pos.mpr ⟨_,inside _ _ ((cert j).1 hn)⟩
  · intro count
    by_contra hn
    obtain ⟨hx,hy,diff⟩ := (cert j).2 hn
    have big : 1<a (16+j.val) := Finset.one_lt_card.mpr ⟨_,inside _ _ hx,_,inside _ _ hy,diff⟩
    omega

private theorem block2 (j : Fin 16) : let n := 32+j.val
    (n≠23 → 0<a n) ∧ (a n=1 → n ∈ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let first : List (ℕ × ℕ × ℕ × ℕ) := [(0,2,1,3), (0,5,0,2), (0,5,1,2), (0,0,2,3), (0,1,2,3), (0,3,1,3), (0,6,1,1), (0,2,2,3), (1,2,2,3), (0,5,2,2), (2,6,1,1), (0,4,0,3), (0,3,2,3), (0,6,1,2), (1,6,1,2), (2,4,0,3)]
  let second : List (ℕ × ℕ × ℕ × ℕ) := [(0,4,2,2), (1,2,1,3), (3,4,1,2), (2,2,0,3), (0,3,0,3), (0,6,0,1), (1,6,0,1), (1,6,1,1), (2,3,0,3), (2,3,1,3), (4,5,0,1), (2,2,2,3), (0,4,1,3), (1,4,1,3), (3,6,0,1), (3,6,1,1)]
  let valid := fun (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2
  have cert : ∀ t : Fin 16, let n := 32+t.val; let x := first.getD t.val (0,0,0,0); let y := second.getD t.val (0,0,0,0)
      (n≠23 → valid n x) ∧ (n ∉ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ) → valid n x ∧ valid n y ∧ x≠y) := by decide +kernel
  constructor
  · intro hn
    exact Finset.card_pos.mpr ⟨_,inside _ _ ((cert j).1 hn)⟩
  · intro count
    by_contra hn
    obtain ⟨hx,hy,diff⟩ := (cert j).2 hn
    have big : 1<a (32+j.val) := Finset.one_lt_card.mpr ⟨_,inside _ _ hx,_,inside _ _ hy,diff⟩
    omega

private theorem block3 (j : Fin 16) : let n := 48+j.val
    (n≠23 → 0<a n) ∧ (a n=1 → n ∈ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let first : List (ℕ × ℕ × ℕ × ℕ) := [(2,3,2,3), (0,7,0,0), (0,7,0,1), (0,4,2,3), (0,5,0,3), (0,5,1,3), (0,0,3,3), (0,1,3,3), (2,5,0,3), (0,7,0,2), (0,2,3,3), (1,2,3,3), (0,5,2,3), (2,7,0,2), (2,2,3,3), (0,3,3,3)]
  let second : List (ℕ × ℕ × ℕ × ℕ) := [(2,4,1,3), (2,6,1,2), (4,5,1,2), (0,7,1,1), (0,6,2,2), (1,6,2,2), (2,7,0,1), (2,4,2,3), (2,6,2,2), (2,5,1,3), (0,7,1,2), (4,4,0,3), (3,4,2,3), (3,6,2,2), (2,7,1,2), (0,6,0,3)]
  let valid := fun (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2
  have cert : ∀ t : Fin 16, let n := 48+t.val; let x := first.getD t.val (0,0,0,0); let y := second.getD t.val (0,0,0,0)
      (n≠23 → valid n x) ∧ (n ∉ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ) → valid n x ∧ valid n y ∧ x≠y) := by decide +kernel
  constructor
  · intro hn
    exact Finset.card_pos.mpr ⟨_,inside _ _ ((cert j).1 hn)⟩
  · intro count
    by_contra hn
    obtain ⟨hx,hy,diff⟩ := (cert j).2 hn
    have big : 1<a (48+j.val) := Finset.one_lt_card.mpr ⟨_,inside _ _ hx,_,inside _ _ hy,diff⟩
    omega

private theorem block4 (j : Fin 16) : let n := 64+j.val
    (n≠23 → 0<a n) ∧ (a n=1 → n ∈ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let first : List (ℕ × ℕ × ℕ × ℕ) := [(0,0,0,4), (0,0,1,4), (0,1,1,4), (1,8,1,1), (0,2,0,4), (0,2,1,4), (0,4,3,3), (0,6,2,3), (0,0,2,4), (0,1,2,4), (0,3,1,4), (2,6,2,3), (0,2,2,4), (0,7,1,3), (2,3,1,4), (0,5,3,3)]
  let second : List (ℕ × ℕ × ℕ × ℕ) := [(0,6,1,3), (0,1,0,4), (0,8,1,1), (2,3,3,3), (2,6,1,3), (1,2,0,4), (1,2,1,4), (1,4,3,3), (0,8,0,2), (0,3,0,4), (1,8,1,2), (3,8,1,1), (0,7,0,3), (1,2,2,4), (2,3,1,4), (3,4,3,3)]
  let valid := fun (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2
  have cert : ∀ t : Fin 16, let n := 64+t.val; let x := first.getD t.val (0,0,0,0); let y := second.getD t.val (0,0,0,0)
      (n≠23 → valid n x) ∧ (n ∉ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ) → valid n x ∧ valid n y ∧ x≠y) := by decide +kernel
  constructor
  · intro hn
    exact Finset.card_pos.mpr ⟨_,inside _ _ ((cert j).1 hn)⟩
  · intro count
    by_contra hn
    obtain ⟨hx,hy,diff⟩ := (cert j).2 hn
    have big : 1<a (64+j.val) := Finset.one_lt_card.mpr ⟨_,inside _ _ hx,_,inside _ _ hy,diff⟩
    omega

private theorem block5 (j : Fin 16) : let n := 80+j.val
    (n≠23 → 0<a n) ∧ (a n=1 → n ∈ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let first : List (ℕ × ℕ × ℕ × ℕ) := [(0,4,0,4), (0,3,2,4), (0,9,0,1), (0,9,1,1), (0,7,2,3), (2,3,2,4), (2,9,0,1), (2,9,1,1), (0,4,2,4), (0,5,0,4), (0,5,1,4), (0,0,3,4), (0,1,3,4), (1,8,1,3), (2,5,1,4), (0,2,3,4)]
  let second : List (ℕ × ℕ × ℕ × ℕ) := [(0,8,2,2), (0,4,1,4), (1,4,1,4), (2,5,3,3), (2,4,0,4), (2,4,1,4), (4,4,3,3), (4,6,2,3), (2,7,2,3), (0,9,0,2), (0,6,3,3), (0,8,0,3), (0,8,1,3), (2,5,0,4), (2,6,3,3), (2,8,0,3)]
  let valid := fun (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2
  have cert : ∀ t : Fin 16, let n := 80+t.val; let x := first.getD t.val (0,0,0,0); let y := second.getD t.val (0,0,0,0)
      (n≠23 → valid n x) ∧ (n ∉ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ) → valid n x ∧ valid n y ∧ x≠y) := by decide +kernel
  constructor
  · intro hn
    exact Finset.card_pos.mpr ⟨_,inside _ _ ((cert j).1 hn)⟩
  · intro count
    by_contra hn
    obtain ⟨hx,hy,diff⟩ := (cert j).2 hn
    have big : 1<a (80+j.val) := Finset.one_lt_card.mpr ⟨_,inside _ _ hx,_,inside _ _ hy,diff⟩
    omega

private theorem block6 (j : Fin 16) : let n := 96+j.val
    (n≠23 → 0<a n) ∧ (a n=1 → n ∈ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let first : List (ℕ × ℕ × ℕ × ℕ) := [(1,2,3,4), (0,5,2,4), (4,9,0,1), (0,8,2,3), (0,3,3,4), (0,6,1,4), (0,10,1,1), (0,7,3,3), (2,3,3,4), (2,6,1,4), (2,10,1,1), (0,4,3,4), (0,6,2,4), (0,9,1,3), (1,10,1,2), (2,4,3,4)]
  let second : List (ℕ × ℕ × ℕ × ℕ) := [(2,8,1,3), (0,9,2,2), (5,8,1,2), (2,2,3,4), (0,6,0,4), (0,10,0,1), (1,6,1,4), (1,10,1,1), (2,6,0,4), (2,10,0,1), (4,5,1,4), (2,7,3,3), (0,9,0,3), (0,10,1,2), (3,6,1,4), (3,10,1,1)]
  let valid := fun (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2
  have cert : ∀ t : Fin 16, let n := 96+t.val; let x := first.getD t.val (0,0,0,0); let y := second.getD t.val (0,0,0,0)
      (n≠23 → valid n x) ∧ (n ∉ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ) → valid n x ∧ valid n y ∧ x≠y) := by decide +kernel
  constructor
  · intro hn
    exact Finset.card_pos.mpr ⟨_,inside _ _ ((cert j).1 hn)⟩
  · intro count
    by_contra hn
    obtain ⟨hx,hy,diff⟩ := (cert j).2 hn
    have big : 1<a (96+j.val) := Finset.one_lt_card.mpr ⟨_,inside _ _ hx,_,inside _ _ hy,diff⟩
    omega

private theorem block7 (j : Fin 16) : let n := 112+j.val
    (n≠23 → 0<a n) ∧ (a n=1 → n ∈ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let first : List (ℕ × ℕ × ℕ × ℕ) := [(2,6,2,4), (0,7,0,4), (0,7,1,4), (4,8,2,3), (0,5,3,4), (1,10,2,2), (0,8,3,3), (1,8,3,3), (2,5,3,4), (0,7,2,4), (0,11,0,1), (0,11,1,1), (4,6,2,4), (0,0,0,5), (0,0,1,5), (0,1,1,5)]
  let second : List (ℕ × ℕ × ℕ × ℕ) := [(2,9,0,3), (2,9,1,3), (7,8,0,1), (5,6,3,3), (0,9,2,3), (2,7,0,4), (2,7,1,4), (4,7,3,3), (2,9,2,3), (0,11,0,0), (2,8,3,3), (4,4,3,4), (4,9,0,3), (2,7,2,4), (0,1,0,5), (0,6,3,4)]
  let valid := fun (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3=n ∧ 2 ∣ q.1*q.2.1 ∧ q.1≤q.2.1 ∧ q.2.2.1≤q.2.2.2
  have cert : ∀ t : Fin 16, let n := 112+t.val; let x := first.getD t.val (0,0,0,0); let y := second.getD t.val (0,0,0,0)
      (n≠23 → valid n x) ∧ (n ∉ ({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ) → valid n x ∧ valid n y ∧ x≠y) := by decide +kernel
  constructor
  · intro hn
    exact Finset.card_pos.mpr ⟨_,inside _ _ ((cert j).1 hn)⟩
  · intro count
    by_contra hn
    obtain ⟨hx,hy,diff⟩ := (cert j).2 hn
    have big : 1<a (112+j.val) := Finset.one_lt_card.mpr ⟨_,inside _ _ hx,_,inside _ _ hy,diff⟩
    omega

private theorem bounded (n : ℕ) (h : n<128) : (n≠23 → 0<a n) ∧ (a n=1 → n∈({0,3,4,7,11,12,15,19,23,30,78,203,219} : Finset ℕ)) := by
  let t : Fin 16 := ⟨n%16,by omega⟩
  have e : n=16*(n/16)+t.val := by dsimp [t]; omega
  generalize he : n/16=b at e
  have hb : b<8 := by omega
  interval_cases b <;> rw [e]
  · exact block0 t
  · exact block1 t
  · exact block2 t
  · exact block3 t
  · exact block4 t
  · exact block5 t
  · exact block6 t
  · exact block7 t

/-- A sum of two cubes leaving a two-square remainder with an even factor. -/
def H1 : Prop := ∀ n : ℕ, 128 ≤ n → ∃ x y : ℕ, x≤y ∧ x^3+y^3 ≤ n ∧
  (n-(x^3+y^3))%4 ≠ 2 ∧ ∀ p ∈ (n-(x^3+y^3)).primeFactors, p%4=3 → Even (padicValNat p (n-(x^3+y^3)))

/-- The only possible singleton counts above the certified prefix. -/
def H2 : Prop := ∀ n : ℕ, 128 ≤ n → a n=1 → n=203 ∨ n=219

/-- In the five-term problem, only inputs failing the two-square test need any fourth powers. -/
def H3 : Prop := ∀ n : ℕ, (∃ p ∈ n.primeFactors, p%4=3 ∧ ¬ Even (padicValNat p n)) →
  ∃ x y z : ℕ, x^4+y^4+z^4 ≤ n ∧ ∀ p ∈ (n-(x^4+y^4+z^4)).primeFactors,
    p%4=3 → Even (padicValNat p (n-(x^4+y^4+z^4)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a271381.main := by
  intro h1 h2 h3
  refine ⟨?_,?_,?_⟩
  · intro n hn
    by_cases small : n<128
    · exact (bounded n small).1 hn
    · obtain ⟨x,y,xy,le,par,good⟩ := h1 n (by omega)
      exact arithmeticRep n x y xy le par good
  · intro n hn
    by_cases small : n<128
    · exact (bounded n small).2 hn
    · rcases h2 n (by omega) hn with h|h <;> rw [h] <;> decide
  · intro n
    by_cases pass : ∀ p ∈ n.primeFactors, p%4=3 → Even (padicValNat p n)
    · obtain ⟨u,v,e⟩ := Nat.eq_sq_add_sq_iff.mpr pass
      exact ⟨u,v,0,0,0,by simpa using e⟩
    · push Not at pass
      obtain ⟨x,y,z,le,good⟩ := h3 n pass
      obtain ⟨u,v,e⟩ := Nat.eq_sq_add_sq_iff.mpr good
      exact ⟨u,v,x,y,z,by omega⟩

end OMA.R_oeis_a271381_R1
