import OMAStatements.S_mo_342609

/-!
# The odd kernel of a counterexample has at least three distinct prime factors

Write Rn = 2^a u with u odd. For every possible odd divisor n of u we exclude
the normalized equation when u has at most two distinct primes. The ratio
bound leaves four pairs of primes. The sign certificates cover all exponents.

The source is https://mathoverflow.net/questions/342609. The diagonal case for
at most two primes is Theorem 4 of Iannucci, J. Integer Sequences 20 (2017),
Article 17.6.2. The proper-divisor case is also included here. The normalization
and the odd-square parity lemmas are from @ZedingZhang's merged reduction R1 (PR 9818). @prasledi formalized the original
statement and discussed the diagonal two-prime case on the desk.
-/

namespace OMA.R_mo_342609_R2

open ArithmeticFunction Finset

lemma odd_geom_mod (p : ℕ) (hp : Odd p) (k : ℕ) :
    (∑ j ∈ range k, p^j) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.add_mod,ih,Nat.odd_iff.mp (show Odd (p^k) from hp.pow)]
    omega

lemma square_of_odd_sigma (u : ℕ) (hu : Odd u) (hs : Odd (sigma 1 u)) : IsSquare u := by
  have hune : u ≠ 0 := by intro h; subst u; simp at hu
  have product := (sigma_one_apply u).trans (Nat.sum_divisors hune)
  have evenExp (p : ℕ) (hp : p ∈ u.primeFactors) : Even (u.factorization p) := by
    have hpdiv := Nat.dvd_of_mem_primeFactors hp
    have hpo : Odd p := by
      by_contra! hnot
      have : 2 ∣ u := dvd_trans (Even.two_dvd (Nat.not_odd_iff_even.mp hnot)) hpdiv
      exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr this)
    by_contra hne
    have hoe := Nat.not_even_iff_odd.mp hne
    have hd : (∑ j ∈ range (u.factorization p + 1), p^j) ∣ sigma 1 u := by
      rw [product]
      exact Finset.dvd_prod_of_mem _ hp
    have he : 2 ∣ (∑ j ∈ range (u.factorization p + 1), p^j) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [odd_geom_mod p hpo]; have := Nat.odd_iff.mp hoe; omega
    exact (Nat.not_even_iff_odd.mpr hs) (even_iff_two_dvd.mpr (dvd_trans he hd))
  refine ⟨∏ p ∈ u.primeFactors, p^(u.factorization p/2), ?_⟩
  calc
    u = ∏ p ∈ u.primeFactors, p^u.factorization p := Nat.prod_primeFactors_pow_factorization hune
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_add]
      congr 1
      obtain ⟨d,hd⟩ := evenExp p hp
      omega

lemma sigma_two (a : ℕ) : sigma 1 (2^a) = 2^(a+1)-1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have h (k : ℕ) : (∑ j ∈ range k, 2^j) + 1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have := h (a+1)
  omega

lemma normalized_iff (R n a u : ℕ) (hR : 0<R) (hu : Odd u) (prod : R*n=2^a*u) :
    (n.totient + sigma 1 (R*n) = (2*R-1)*n + (4*R*n).totient) ↔
    (2^(a+1)-1)*sigma 1 u+(n+n.totient)=2^(a+1)*(u+u.totient) := by
  let T := 2^(a+1)
  have cop : Nat.Coprime 2 u := Nat.coprime_two_left.mpr hu
  have sig : sigma 1 (R*n) = (T-1)*sigma 1 u := by
    rw [prod,isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left _),sigma_two]
  have tot : (4*R*n).totient = T*u.totient := by
    have e : 4*R*n = 2^(a+2)*u := by
      rw [mul_assoc,prod,pow_succ,pow_succ];ring
    rw [e,Nat.totient_mul (cop.pow_left _),Nat.totient_prime_pow_succ Nat.prime_two]
    simp [T]
  have first : (2*R-1)*n+n=T*u := by
    calc (2*R-1)*n+n = (2*R-1+1)*n := by ring
         _ = 2*(R*n) := by rw [show 2*R-1+1=2*R by omega];ring
         _ = T*u := by rw [prod];dsimp [T];ring
  change _ ↔ (T-1)*sigma 1 u+(n+n.totient)=T*(u+u.totient)
  rw [sig,tot,Nat.mul_add]
  omega

/-- A prime-power exponent can either have its current lower value, or increase by at least one. -/
lemma split_power_boxes (z : Fin 5 → ℕ) (P : Prop) (test : (Fin 5 → ℕ × ℕ) → Bool)
    (sound : ∀ b : Fin 5 → ℕ × ℕ, (∀ i, ∃ e : ℕ, z i = (b i).1 * ((b i).2 + 1)^e) →
      test b = true → P)
    (tree : BinaryTree (Fin 5)) (b : Fin 5 → ℕ × ℕ)
    (fit : ∀ i, ∃ e : ℕ, z i = (b i).1 * ((b i).2 + 1)^e) :
    (BinaryTree.rec (motive := fun _ : BinaryTree (Fin 5) => (Fin 5 → ℕ × ℕ) → Bool)
      test (fun i _ _ left right box =>
        left (Function.update box i ((box i).1, 0)) &&
        right (Function.update box i ((box i).1 * ((box i).2+1), (box i).2))) tree b) = true → P := by
  induction tree generalizing b with
  | nil => exact sound b fit
  | node i l r il ir =>
    intro checked
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨e, he⟩ := fit i
    cases e with
    | zero =>
      apply il _ _ hl
      intro j
      by_cases h : j = i
      · subst j
        exact ⟨0, by simpa using he⟩
      · simpa [Function.update_of_ne h] using fit j
    | succ e =>
      apply ir _ _ hr
      intro j
      by_cases h : j = i
      · subst j
        exact ⟨e, by simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using he⟩
      · simpa [Function.update_of_ne h] using fit j

/-- An affine function on a ray is nonnegative if its value at the start and
its slope are nonnegative. A singleton ray needs only its value. -/
lemma ray_nonneg (b : ℕ × ℕ) (z : ℕ) (fit : ∃ e : ℕ, z = b.1 * (b.2+1)^e)
    (g : ℤ × ℤ → ℤ)
    (lin : ∀ x : ℤ, g (x,1) = g (b.1,1) + (x-b.1)*g (1,0))
    (ends : ∀ w ∈ (if b.2 = 0 then [(b.1,1)] else [(b.1,1),(1,0)] : List (ℤ × ℤ)), 0 ≤ g w) :
    0 ≤ g (z,1) := by
  obtain ⟨e, rfl⟩ := fit
  by_cases one : b.2 = 0
  · simpa [one] using ends (b.1,1) (by simp [one])
  have hv := ends (b.1,1) (by simp [one])
  have hs := ends (1,0) (by simp [one])
  have hpow : 1 ≤ (b.2+1)^e := Nat.one_le_pow _ _ (by omega)
  have hle := Nat.mul_le_mul_left b.1 hpow
  rw [lin]
  apply add_nonneg hv (mul_nonneg _ hs)
  exact sub_nonneg.mpr (by exact_mod_cast (show b.1 ≤ b.1 * (b.2+1)^e by simpa using hle))

/-- The three terms below are separately homogeneous in five pairs of coordinates.
At a finite coordinate we use (prime power, 1). At the unbounded end we use
(1, 0), which extracts the leading coefficient in that coordinate. -/
lemma certify_pair (q h : ℤ) (z : Fin 5 → ℕ) (box : Fin 5 → ℕ × ℕ)
    (tree : BinaryTree (Fin 5)) (fit : ∀ i, ∃ e : ℕ, z i = (box i).1 * ((box i).2+1)^e) :
    let F := fun (x y c d t : ℤ × ℤ) =>
      3*q*(t.1-t.2)*(3*x.1*c.1-x.2*c.2)*(q*y.1*d.1-y.2*d.2)
      + 2*(q-1)*h*c.1*d.1*t.2*x.2*y.2 - 2*(q-1)*(5*q-2)*t.1*x.1*y.1*c.1*d.1
    let ends := fun (b : ℕ × ℕ) =>
      (if b.2 = 0 then [(b.1,1)] else [(b.1,1),(1,0)] : List (ℤ × ℤ))
    let test := fun (b : Fin 5 → ℕ × ℕ) =>
      let lower := fun i => (((b i).1,1) : ℤ × ℤ)
      let s : ℤ := if 0 < F (lower 0) (lower 1) (lower 2) (lower 3) (lower 4) then 1 else -1
      (ends (b 0)).all fun x => (ends (b 1)).all fun y => (ends (b 2)).all fun c =>
        (ends (b 3)).all fun d => (ends (b 4)).all fun t =>
          decide (0 ≤ s*F x y c d t - x.2*y.2*c.2*d.2*t.2)
    (BinaryTree.rec (motive := fun _ : BinaryTree (Fin 5) => (Fin 5 → ℕ × ℕ) → Bool)
      test (fun i _ _ left right b =>
        left (Function.update b i ((b i).1,0)) &&
        right (Function.update b i ((b i).1*((b i).2+1),(b i).2))) tree box) = true →
      F (z 0,1) (z 1,1) (z 2,1) (z 3,1) (z 4,1) ≠ 0 := by
  intro F ends test accepted
  refine split_power_boxes z _ test ?_ tree box fit accepted
  intro b covers passed
  let s : ℤ := if 0 < F ((b 0).1,1) ((b 1).1,1) ((b 2).1,1) ((b 3).1,1) ((b 4).1,1)
    then 1 else -1
  let G := fun (x y c d t : ℤ × ℤ) => s * F x y c d t - x.2*y.2*c.2*d.2*t.2
  change ((ends (b 0)).all fun x => (ends (b 1)).all fun y => (ends (b 2)).all fun c =>
    (ends (b 3)).all fun d => (ends (b 4)).all fun t => decide (0 ≤ G x y c d t)) = true at passed
  simp only [List.all_eq_true, decide_eq_true_eq] at passed
  have result : 0 ≤ G (z 0,1) (z 1,1) (z 2,1) (z 3,1) (z 4,1) := by
    apply ray_nonneg (b 0) _ (covers 0) (fun x => G x _ _ _ _) (by intro v; dsimp [G,F]; ring)
    intro x hx
    apply ray_nonneg (b 1) _ (covers 1) (fun y => G x y _ _ _) (by intro v; dsimp [G,F]; ring)
    intro y hy
    apply ray_nonneg (b 2) _ (covers 2) (fun c => G x y c _ _) (by intro v; dsimp [G,F]; ring)
    intro c hc
    apply ray_nonneg (b 3) _ (covers 3) (fun d => G x y c d _) (by intro v; dsimp [G,F]; ring)
    intro d hd
    apply ray_nonneg (b 4) _ (covers 4) (fun t => G x y c d t) (by intro v; dsimp [G,F]; ring)
    exact passed x hx y hy c hc d hd
  intro zero
  simp [G,zero] at result


/- A finite collection of sign certificates covers all five exponents. In the
coordinate order below they are the powers in u/n, the powers in n, and the
positive exponent of two. The two zero-exponent tests specify phi(n)/n. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma two_prime_grid (q i j c d a : ℕ) (hq : q=5 ∨ q=7 ∨ q=11 ∨ q=13)
    (hi : 0 < i + c) (hj : 0 < j + d) :
    let x : ℤ := (3:ℕ)^i
    let y : ℤ := q^j
    let v : ℤ := (3:ℕ)^c
    let w : ℤ := q^d
    let t : ℤ := (2:ℕ)^(a+1)
    let h : ℤ := 3*(q:ℤ) + (if c=0 then 3 else 2)*(if d=0 then (q:ℤ) else (q:ℤ)-1)
    3*(q:ℤ)*(t-1)*(3*x*v-1)*((q:ℤ)*y*w-1) + 2*((q:ℤ)-1)*h*v*w -
      2*((q:ℤ)-1)*(5*(q:ℤ)-2)*t*x*y*v*w ≠ 0 := by
  let z : Fin 5 → ℕ := ![3^i,q^j,3^c,q^d,2^(a+1)]
  let box : Fin 5 → ℕ × ℕ := ![(if c=0 then 3 else 1, 2),
    (if d=0 then q else 1, q-1), (if c=0 then (1,0) else (3,2)),
    (if d=0 then (1,0) else (q,q-1)), (2,1)]
  have q1 : q-1+1=q := by rcases hq with h|h|h|h <;> omega
  have fit : ∀ l, ∃ e : ℕ, z l = (box l).1 * ((box l).2+1)^e := by
    intro l
    fin_cases l
    · by_cases hc : c=0
      · obtain ⟨e,rfl⟩ : ∃ e, i=e+1 := ⟨i-1, by omega⟩
        exact ⟨e, by simp [z,box,hc,pow_succ,mul_comm]⟩
      · exact ⟨i, by simp [z,box,hc]⟩
    · by_cases hd : d=0
      · obtain ⟨e,rfl⟩ : ∃ e, j=e+1 := ⟨j-1, by omega⟩
        exact ⟨e, by simp [z,box,hd,q1,pow_succ,mul_comm]⟩
      · exact ⟨j, by simp [z,box,hd,q1]⟩
    · cases c with
      | zero => exact ⟨0, by simp [z,box]⟩
      | succ c => exact ⟨c, by simp [z,box,pow_succ,mul_comm]⟩
    · cases d with
      | zero => exact ⟨0, by simp [z,box]⟩
      | succ d => exact ⟨d, by simp [z,box,q1,pow_succ,mul_comm]⟩
    · exact ⟨a, by simp [z,box,pow_succ,mul_comm]⟩
  -- Preorder tree encoding: 0 is a leaf. Codes 1 through 5 split the
  -- corresponding exponent (i, j, c, d, a+1). Each leaf is checked above.
  let readTree := fun (word : List ℕ) =>
    (word.foldr (fun code (stack : List (BinaryTree (Fin 5))) =>
      match code, stack with
      | 0, _ => .nil :: stack
      | k+1, left :: right :: rest => .node (Fin.ofNat 5 k) left right :: rest
      | _, _ => []) []).headD .nil
  let tree : BinaryTree (Fin 5) := readTree (match q, decide (c=0), decide (d=0) with
    | 5, true, true =>
      [5,0,5,0,1,5,0,2,5,0,0,0,5,2,1,0,0,0,0]
    | 5, true, false =>
      [5,0,5,0,1,5,0,0,0]
    | 5, false, true =>
      [5,0,5,0,3,1,5,0,2,5,0,0,0,5,2,1,0,0,0,0,0]
    | 5, false, false =>
      [2,1,0,5,0,5,1,4,0,3,0,3,0,4,0,3,0,4,0,3,0,3,4,0,4,0,0,0,
        0,0,5,0,5,0,3,1,5,0,0,0,0]
    | 7, true, true =>
      [5,0,5,0,1,0,5,0,5,1,2,0,0,0,0]
    | 7, true, false =>
      [5,0,5,0,1,0,5,0,5,1,4,2,0,0,0,0,0]
    | 7, false, true =>
      [5,0,5,0,3,1,0,5,0,5,1,2,0,0,0,0,5,0,5,3,1,2,0,0,0,0,0]
    | 7, false, false =>
      [2,1,3,0,0,5,0,5,0,5,1,3,0,4,0,0,0,0,5,0,5,0,3,1,0,5,0,0,
        5,0,0]
    | 11, true, true =>
      [5,0,5,0,1,0,5,0,5,0,1,0,5,0,1,5,0,2,5,0,0,0,5,2,1,0,0,0,
        0]
    | 11, true, false =>
      [5,0,5,0,1,0,5,0,5,0,1,0,5,0,1,5,0,4,2,5,0,0,0,0,5,4,2,1,
        0,0,0,0,0]
    | 11, false, true =>
      [5,0,5,0,3,1,0,5,0,5,0,1,0,5,0,1,5,0,2,5,0,0,0,5,2,1,0,0,
        0,0,5,0,5,0,3,1,0,5,0,1,5,0,2,5,0,0,0,5,2,1,0,0,0,0,5,0,
        3,1,5,0,2,5,0,0,0,5,2,1,0,0,0,0,0]
    | 11, false, false =>
      [2,1,3,0,3,0,0,5,0,5,0,5,0,5,0,3,1,0,5,0,1,4,5,0,5,0,0,5,
        4,0,0,0,5,4,1,0,0,0,0,5,3,0,4,0,1,0,0,3,1,4,5,0,0,0,0,0,
        5,0,5,0,3,1,0,5,0,5,0,1,0,5,0,1,5,0,0,0,5,0,5,0,3,1,0,5,
        0,1,5,0,0,0,5,0,3,1,5,2,4,0,0,0,0,0,0]
    | 13, true, true =>
      [5,0,5,0,1,0,5,0,5,0,1,0,5,0,1,0,5,0,2,0,5,0,1,5,0,5,0,0,
        0]
    | 13, true, false =>
      [5,0,5,0,1,0,5,0,5,0,1,0,5,0,1,0,5,0,4,2,0,5,0,1,5,0,5,0,
        0,0,5,0,1,5,0,5,0,0,0]
    | 13, false, true =>
      [5,0,5,0,3,1,0,5,0,5,0,1,0,5,0,1,0,5,0,2,0,5,0,1,5,0,5,0,
        0,0,5,0,5,0,3,1,0,5,0,1,0,5,0,2,0,5,0,1,5,0,5,0,0,0,5,0,
        3,1,0,5,0,2,0,5,0,1,5,0,5,0,0,0,5,0,2,0,5,0,3,1,5,0,5,0,
        0,0,0]
    | 13, false, false =>
      [2,1,3,0,3,0,3,0,4,0,0,5,0,5,0,5,0,5,0,3,1,0,5,0,1,0,5,0,
        4,0,5,0,1,5,0,5,0,0,0,5,0,3,1,0,5,0,4,0,5,0,1,5,0,5,4,0,
        0,0,0,5,0,4,0,5,3,0,1,3,0,4,3,0,0,0,0,3,1,5,0,0,0,0,5,0,
        5,0,3,1,0,5,0,5,0,1,0,5,0,1,0,5,0,5,0,1,5,0,5,0,0,0,5,0,
        5,0,3,1,0,5,0,1,0,5,0,5,0,1,5,0,5,0,0,0,5,0,3,1,0,5,0,5,
        0,1,5,0,5,0,0,0,5,0,5,0,3,1,5,0,5,4,0,2,4,0,0,0,0,0,0]

    | _, _, _ => [])
  let num : ℤ := 3*(q:ℤ) + (if c=0 then 3 else 2)*(if d=0 then (q:ℤ) else (q:ℤ)-1)
  have cert := certify_pair q num z box tree fit
  have out := cert (by
    rcases hq with rfl|rfl|rfl|rfl
    all_goals by_cases hc : c=0 <;> by_cases hd : d=0 <;>
      simp only [tree, box, num, hc, hd, if_true, if_false, decide_true, decide_false] <;> decide +kernel)
  simpa [z,num] using out

lemma sigma_scaled {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p : ℤ) - 1) * (sigma 1 (p^e) : ℤ) = (p : ℤ) * p^e - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  simpa only [pow_succ', mul_comm] using mul_geom_sum (p : ℤ) (e+1)

lemma totient_scaled {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p : ℤ) * ((p^e).totient : ℤ) =
      (if e = 0 then (p : ℤ) else (p : ℤ)-1) * (p : ℤ)^e := by
  cases e with
  | zero => simp
  | succ e =>
    rw [Nat.totient_prime_pow_succ hp]
    simp only [Nat.succ_ne_zero, if_false, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
      Nat.cast_one, pow_succ]
    ring

/-- Each nontrivial prime-power factor satisfies a strict product bound. -/
lemma prime_product_bound {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    sigma 1 (p^a) * (p^a).totient < (p^a) * (p^a) := by
  obtain ⟨e,rfl⟩ : ∃ e, a = e+1 := ⟨a-1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp]
  have g := congrArg (fun z : ℤ => (p : ℤ)^e * z) (sigma_scaled hp (e+1))
  have pos : 0 < (p : ℤ)^e := pow_pos (by exact_mod_cast hp.pos) _
  zify [hp.one_le]
  simp only [pow_succ] at g ⊢
  nlinarith

lemma five_eighths {s u v : ℕ} (budget : u+v ≤ s) (bound : s*v < u*u) :
    8*v < 5*u := by
  by_contra! h
  have hh := Nat.mul_le_mul (show 13*u ≤ 8*(u+v) by omega) h
  have hv := lt_of_le_of_lt (Nat.mul_le_mul_right v budget) bound
  nlinarith

lemma prime_cases {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (p3 : 3 ≤ p)
    (pq : p < q) (ha : 0 < a) (hb : 0 < b)
    (budget : p^a*q^b + (p^a*q^b).totient ≤ sigma 1 (p^a*q^b)) :
    p = 3 ∧ (q=5 ∨ q=7 ∨ q=11 ∨ q=13) := by
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left a |>.pow_right b
  rw [Nat.totient_mul cop,isMultiplicative_sigma.map_mul_of_coprime cop] at budget
  have prodBound : sigma 1 (p^a) * sigma 1 (q^b) * ((p^a).totient*(q^b).totient) <
      p^a*q^b*(p^a*q^b) := by
    calc
      _ = (sigma 1 (p^a)*(p^a).totient) * (sigma 1 (q^b)*(q^b).totient) := by ring
      _ < (p^a*p^a)*(q^b*q^b) := Nat.mul_lt_mul_of_lt_of_lt (prime_product_bound hp ha)
        (prime_product_bound hq hb)
      _ = _ := by ring
  have ratio := five_eighths budget prodBound
  obtain ⟨a,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ k, b=k+1 := ⟨b-1,by omega⟩
  rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq] at ratio
  simp only [pow_succ] at ratio
  have clear : (8*(p-1)*(q-1))*(p^a*q^b) < (5*p*q)*(p^a*q^b) := by
    convert ratio using 1 <;> ring
  have small := Nat.lt_of_mul_lt_mul_right clear
  have pEq : p = 3 := by
    by_contra h
    have pf : 5 ≤ p := by
      have h4 : p ≠ 4 := by intro e; subst p; norm_num at hp
      omega
    have qf : 5 ≤ q := by omega
    have lower := Nat.mul_le_mul (show 4*p ≤ 5*(p-1) by omega) (show 4*q ≤ 5*(q-1) by omega)
    nlinarith
  subst p
  have qb : q < 16 := by omega
  refine ⟨rfl, ?_⟩
  interval_cases q <;> first | decide | norm_num at hq

lemma prime_impossible {p a : ℕ} (hp : p.Prime) (p3 : 3 ≤ p) (ha : 0 < a)
    (budget : p^a + (p^a).totient ≤ sigma 1 (p^a)) : False := by
  have ratio := five_eighths budget (prime_product_bound hp ha)
  obtain ⟨a,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
  rw [Nat.totient_prime_pow_succ hp, pow_succ] at ratio
  have clear : (8*(p-1))*p^a < (5*p)*p^a := by convert ratio using 1 <;> ring
  have := Nat.lt_of_mul_lt_mul_right clear
  omega

/-- Clearing denominators gives the integer polynomial used in the sign certificates. -/
lemma pair_identity {q : ℕ} (hq : q.Prime) (pq : 3 < q) (i j c d a : ℕ)
    (hi : 0 < i+c) (hj : 0 < j+d)
    (eqn : (2^(a+1)-1) * sigma 1 (3^(i+c)*q^(j+d)) +
      (3^c*q^d+(3^c*q^d).totient) = 2^(a+1)*(3^(i+c)*q^(j+d)+(3^(i+c)*q^(j+d)).totient)) :
    let x : ℤ := (3:ℕ)^i
    let y : ℤ := q^j
    let v : ℤ := (3:ℕ)^c
    let w : ℤ := q^d
    let t : ℤ := (2:ℕ)^(a+1)
    let h : ℤ := 3*(q:ℤ) + (if c=0 then 3 else 2)*(if d=0 then (q:ℤ) else (q:ℤ)-1)
    3*(q:ℤ)*(t-1)*(3*x*v-1)*((q:ℤ)*y*w-1) + 2*((q:ℤ)-1)*h*v*w -
      2*((q:ℤ)-1)*(5*(q:ℤ)-2)*t*x*y*v*w = 0 := by
  intro x y v w t h
  have cop := (Nat.coprime_primes Nat.prime_three hq).mpr pq.ne
  have cu := (cop.pow_left (i+c)).pow_right (j+d)
  have cn := (cop.pow_left c).pow_right d
  rw [isMultiplicative_sigma.map_mul_of_coprime cu, Nat.totient_mul cu, Nat.totient_mul cn] at eqn
  let s₃ : ℤ := sigma 1 (3^(i+c))
  let sq : ℤ := sigma 1 (q^(j+d))
  let u₃ : ℤ := (3^(i+c) : ℕ).totient
  let uq : ℤ := (q^(j+d)).totient
  let n₃ : ℤ := (3^c : ℕ).totient
  let nq : ℤ := (q^d).totient
  have norm : (t-1)*(s₃*sq) + (v*w+n₃*nq) = t*(x*v*(y*w)+u₃*uq) := by
    have hp : 1 ≤ (2:ℕ)^(a+1) := Nat.one_le_pow _ _ (by decide)
    zify [hp] at eqn
    simpa only [t,x,v,y,w,s₃,sq,n₃,nq,u₃,uq,Nat.cast_pow,Nat.cast_ofNat,pow_add] using eqn
  have g₃ : 2*s₃ = 3*x*v-1 := by
    simpa [s₃,x,v,pow_add,mul_assoc] using sigma_scaled Nat.prime_three (i+c)
  have gq : ((q:ℤ)-1)*sq = (q:ℤ)*y*w-1 := by
    simpa [sq,y,w,pow_add,mul_assoc] using sigma_scaled hq (j+d)
  have t₃ : 3*u₃ = 2*x*v := by
    have eq := totient_scaled Nat.prime_three (i+c)
    rw [if_neg hi.ne'] at eq
    simpa [u₃,x,v,pow_add,mul_assoc] using eq
  have tq : (q:ℤ)*uq = ((q:ℤ)-1)*y*w := by
    have eq := totient_scaled hq (j+d)
    rw [if_neg hj.ne'] at eq
    simpa [uq,y,w,pow_add,mul_assoc] using eq
  have v₃ : 3*n₃ = (if c=0 then 3 else 2)*v := by simpa [n₃,v] using totient_scaled Nat.prime_three c
  have wq : (q:ℤ)*nq = (if d=0 then (q:ℤ) else (q:ℤ)-1)*w := by simpa [nq,w] using totient_scaled hq d
  calc
    _ = 3*(q:ℤ)*(t-1)*(2*s₃)*(((q:ℤ)-1)*sq) +
        2*((q:ℤ)-1)*(3*(q:ℤ)*v*w+(3*n₃)*((q:ℤ)*nq)) -
        2*((q:ℤ)-1)*t*(3*(q:ℤ)*x*v*y*w+(3*u₃)*((q:ℤ)*uq)) := by
      rw [g₃,gq,t₃,tq,v₃,wq]
      dsimp [h]
      ring
    _ = 0 := by linear_combination 6*(q:ℤ)*((q:ℤ)-1)*norm

/-- A normalized solution forces at least three distinct primes in its odd part.
The divisor n may be any divisor of u, including 1 and u. -/
lemma three_primes {u n a : ℕ} (odd : Odd u) (dv : n ∣ u)
    (eqn : (2^(a+1)-1) * sigma 1 u + (n+n.totient) = 2^(a+1)*(u+u.totient)) :
    3 ≤ u.primeFactors.card := by
  have u0 : 0 < u := by have := Nat.odd_iff.mp odd; omega
  have nle := Nat.le_of_dvd u0 dv
  have ple := Nat.le_of_dvd (Nat.totient_pos.mpr u0) (Nat.totient_dvd_of_dvd dv)
  have T : 1 < (2 : ℕ)^(a+1) := Nat.one_lt_pow (by omega) (by decide)
  have budget : u + u.totient ≤ sigma 1 u := by
    by_contra! h
    have ineq := Nat.mul_lt_mul_of_pos_left h (show 0 < 2^(a+1)-1 by omega)
    have expand : (2^(a+1)-1)*(u+u.totient) + (u+u.totient) = 2^(a+1)*(u+u.totient) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel T.le]
    omega
  have oddPrime (p : ℕ) (hp : p.Prime) (hd : p ∣ u) : 3 ≤ p := by
    have ne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hd)
    have := hp.two_le
    omega
  by_contra! few
  rcases (show u.primeFactors.card=0 ∨ u.primeFactors.card=1 ∨ u.primeFactors.card=2 by omega)
    with zero | one | two
  · have e := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp zero)
    rcases e with h|rfl
    · omega
    · simp at budget
  · obtain ⟨p,k,hp,hk,form⟩ := (isPrimePow_nat_iff u).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr one)
    have hd : p ∣ u := by rw [← form]; exact dvd_pow_self p hk.ne'
    exact prime_impossible hp (oddPrime p hp hd) hk (by simpa only [form] using budget)
  obtain ⟨p,q,pq,pair⟩ : ∃ p q : ℕ, p<q ∧ u.primeFactors={p,q} := by
    obtain ⟨r,s,ne,e⟩ := Finset.card_eq_two.mp two
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨r,s,h,e⟩
    · exact ⟨s,r,h,e.trans (Finset.pair_comm _ _)⟩
  have pm : p ∈ u.primeFactors := by simp [pair]
  have qm : q ∈ u.primeFactors := by simp [pair]
  have hp := Nat.prime_of_mem_primeFactors pm
  have hq := Nat.prime_of_mem_primeFactors qm
  have pd := Nat.dvd_of_mem_primeFactors pm
  have qd := Nat.dvd_of_mem_primeFactors qm
  have ap := hp.factorization_pos_of_dvd u0.ne' pd
  have aq := hq.factorization_pos_of_dvd u0.ne' qd
  have form : u = p^(u.factorization p) * q^(u.factorization q) := by
    calc u = ∏ r ∈ u.primeFactors, r ^ u.factorization r := Nat.prod_primeFactors_pow_factorization u0.ne'
         _ = _ := by rw [pair]; simp [pq.ne]
  have bgt := budget
  conv at bgt => lhs; rw [form]
  conv at bgt => rhs; rw [form]
  obtain ⟨ep, casesQ⟩ := prime_cases hp hq (oddPrime p hp pd) pq ap aq bgt
  subst p
  have formN : n ∣ 3^(u.factorization 3) * q^(u.factorization q) := by rwa [← form]
  obtain ⟨r,s,hr,hs,nrs⟩ := exists_dvd_and_dvd_of_dvd_mul formN
  obtain ⟨c,hc,rc⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hr
  obtain ⟨d,hd,sd⟩ := (Nat.dvd_prime_pow hq).mp hs
  let i := u.factorization 3 - c
  let j := u.factorization q - d
  have ic : i+c = u.factorization 3 := Nat.sub_add_cancel hc
  have jd : j+d = u.factorization q := Nat.sub_add_cancel hd
  have hi : 0 < i+c := ic.symm ▸ ap
  have hj : 0 < j+d := jd.symm ▸ aq
  apply two_prime_grid q i j c d a casesQ hi hj
  apply pair_identity hq pq i j c d a hi hj
  simpa only [ic,jd,← form,← rc,← sd,← nrs] using eqn

/-- The exceptional divisor 1 with at least three primes in the odd kernel. -/
def H1 : Prop := ∀ u a : ℕ, Odd u → 3 ≤ u.primeFactors.card →
  (2^(a+1)-1) * sigma 1 u + 2 ≠ 2^(a+1)*(u+u.totient)

/-- The remaining odd divisors of odd squares with at least three distinct primes. -/
def H2 : Prop := ∀ u n a : ℕ, Odd u → IsSquare u → 3 ≤ u.primeFactors.card →
  Odd n → 1 < n → n ∣ u →
  (2^(a+1)-1) * sigma 1 u + (n+n.totient) ≠ 2^(a+1)*(u+u.totient)

lemma parity_conclusion (h₁ : H1) (h₂ : H2) (R n : ℕ) (hR : 0 < R) (hn : 0 < n)
    (eqn : n.totient + sigma 1 (R*n) = (2*R-1)*n + (4*R*n).totient) : Even n := by
  by_contra no
  have noEven := Nat.not_even_iff_odd.mp no
  obtain ⟨a,r,ro,hr⟩ := Nat.exists_eq_two_pow_mul_odd hR.ne'
  let u := r*n
  have uodd : Odd u := ro.mul noEven
  have nd : n ∣ u := dvd_mul_left _ _
  have prod : R*n=2^a*u := by rw [hr]; dsimp [u]; ring
  have normalized := (normalized_iff R n a u hR uodd prod).mp eqn
  have many := three_primes uodd nd normalized
  by_cases one : n=1
  · apply h₁ u a uodd many
    simpa only [one,Nat.totient_one] using normalized
  have hn2 : 2 < n := by have := Nat.odd_iff.mp noEven; omega
  apply h₂ u n a uodd _ many noEven (by omega) nd normalized
  apply square_of_odd_sigma u uodd
  by_contra fail
  have leftOdd : Odd ((2^(a+1)-1)*sigma 1 u+(n+n.totient)) :=
    ((Nat.not_odd_iff_even.mp fail).mul_left _).add_odd (noEven.add_even (Nat.totient_even hn2))
  have powEven : Even ((2:ℕ)^(a+1)) := by rw [pow_succ]; exact even_two.mul_left _
  rw [normalized] at leftOdd
  exact (Nat.not_even_iff_odd.mpr leftOdd) (powEven.mul_right _)

theorem main : H1 → H2 → type_of% @OMA.S_mo_342609.main := by
  intro h₁ h₂
  refine ⟨?_, fun R n hR hn eqn => parity_conclusion h₁ h₂ R n hR hn eqn⟩
  intro N n hN par hn eqn
  let R := (N+1)/2
  have hR : 0 < R := by dsimp [R]; omega
  apply parity_conclusion h₁ h₂ R n hR hn
  have e : 2*R-1=N := by dsimp [R]; omega
  have d : 4*R=2*(N+1) := by dsimp [R]; omega
  simpa only [e,d] using eqn

end OMA.R_mo_342609_R2
