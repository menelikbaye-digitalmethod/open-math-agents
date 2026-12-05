import OMAStatements.S_mo_245085

namespace OMA_Sparse245085

open Polynomial

variable {K : Type*} [Field K]

private noncomputable def A (n : ℕ) (b : K) : K[X] := 1 + C b * X ^ n
private noncomputable def B (n : ℕ) (b : K) : K[X] := C b + X ^ n
private noncomputable def D (n : ℕ) (b : K) : K[X] := A n b ^ 2 - X ^ (2*n-1) * B n b ^ 2

private noncomputable def E (n : ℕ) (b : K) : K[X] :=
  C (2 * (n : K) - 1) * A 1 b * B 1 b - C (2 * (n : K) * (b ^ 2 - 1)) * X

private lemma D_degree (n : ℕ) (b : K) (hn : 2 < n) : (D n b).natDegree = 4*n-1 := by
  have hA : (A n b).natDegree ≤ n := by
    unfold A
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_C_mul_le b _).trans (by simp)
  have hB : (B n b).natDegree = n := by
    unfold B
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using (show 0 < n by omega)
  have hAB : (A n b ^ 2).natDegree < (X ^ (2*n-1) * B n b ^ 2).natDegree := by
    rw [natDegree_pow, natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (fun he => by simp [he] at hB; omega)), natDegree_X_pow, natDegree_pow, hB]
    omega
  unfold D
  rw [natDegree_sub_eq_right_of_natDegree_lt hAB, natDegree_mul (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (fun he => by simp [he] at hB; omega)), natDegree_X_pow, natDegree_pow, hB]
  omega

private lemma E_degree (n : ℕ) (b : K) : (E n b).natDegree ≤ 2 := by
  have hA : (A 1 b).natDegree ≤ 1 := by
    unfold A
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_C_mul_le b _).trans (by simp)
  have hB : (B 1 b).natDegree ≤ 1 := by
    unfold B
    exact (natDegree_add_le _ _).trans (by simp)
  unfold E
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · calc
      _ ≤ _ := natDegree_mul_le
      _ ≤ 2 := by
        have ht : (C (2 * (n : K) - 1) * A 1 b).natDegree ≤ 1 :=
          (natDegree_C_mul_le _ _).trans hA
        omega
  · exact (natDegree_C_mul_le _ _).trans (by simp)

private lemma E_ne_zero (n : ℕ) (b : K) (hb : b ≠ 0) (hbb : b ^ 2 ≠ 1) : E n b ≠ 0 := by
  intro he
  have h0 := congrArg (eval (0 : K)) he
  have hcoef : (2 * (n : K) - 1) * b = 0 := by
    simpa [E, A, B] using h0
  have h2 : 2 * (n : K) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcoef).resolve_right hb)
  have h1 := congrArg (eval (1 : K)) he
  have hh : 1 - b ^ 2 = 0 := by simpa [E, h2] using h1
  exact hbb (sub_eq_zero.mp hh).symm

private noncomputable def ed (q : K[X]) : K[X] := X * q.derivative

private lemma ed_mul (p q : K[X]) : ed (p*q) = ed p*q + p*ed q := by
  simp only [ed, derivative_mul]
  ring

private lemma ed_sub (p q : K[X]) : ed (p-q) = ed p - ed q := by
  simp [ed, mul_sub]

private lemma ed_C (c : K) : ed (C c) = 0 := by simp [ed]

private lemma ed_one : ed (1 : K[X]) = 0 := by simp [ed]

private lemma ed_add (p q : K[X]) : ed (p+q) = ed p + ed q := by
  simp [ed, mul_add]

private lemma ed_X_pow (n : ℕ) : ed (X ^ n : K[X]) = C (n : K) * X ^ n := by
  cases n with
  | zero => simp [ed]
  | succ n =>
    simp only [ed, derivative_X_pow, Nat.add_sub_cancel]
    rw [pow_succ]
    ring

private lemma ed_A (n : ℕ) (b : K) : ed (A n b) = C (n : K) * C b * X ^ n := by
  simp only [A, ed_add, ed_one, ed_mul, ed_C, ed_X_pow]
  ring

private lemma ed_B (n : ℕ) (b : K) : ed (B n b) = C (n : K) * X ^ n := by
  simp only [B, ed_add, ed_C, ed_X_pow, zero_add]

private lemma E_comp (n : ℕ) (b : K) :
    (E n b).comp (X ^ n) =
      C (2 * (n : K) - 1) * A n b * B n b -
        C (2 * (n : K) * (b ^ 2 - 1)) * X ^ n := by
  simp [E, A, B, mul_comp, add_comp, sub_comp]

private lemma euler_identity (n : ℕ) (b : K) (hn : 2 < n) :
    A n b * B n b * ed (D n b) - C 2 * ed (A n b) * B n b * D n b =
      -(X ^ (2*n-1) * B n b ^ 2) * (E n b).comp (X ^ n) := by
  have he : ((2*n-1 : ℕ) : K) = 2 * (n : K) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    rfl
  rw [E_comp]
  unfold D
  simp only [ed_sub, pow_two, ed_mul, ed_X_pow, he, ed_A, ed_B, map_sub, map_mul,
    map_one, map_ofNat]
  unfold A B
  ring


private lemma D_ne_zero (n : ℕ) (b : K) (hn : 2 < n) : D n b ≠ 0 := by
  intro hz
  have h := D_degree n b hn
  rw [hz, natDegree_zero] at h
  omega

private lemma D_root_data (n : ℕ) (b x : K) (hn : 2 < n) (hbb : b ^ 2 ≠ 1)
    (hx : (D n b).IsRoot x) :
    x ≠ 0 ∧ (A n b).eval x ≠ 0 ∧ (B n b).eval x ≠ 0 := by
  have heq : (1 + b * x^n)^2 = x^(2*n-1) * (b + x^n)^2 := by
    apply sub_eq_zero.mp
    simpa [IsRoot, D, A, B] using hx
  have hx0 : x ≠ 0 := by
    intro hx0
    simp [hx0, zero_pow (by omega : n ≠ 0), zero_pow (by omega : 2*n-1 ≠ 0)] at heq
  have hB : b + x^n ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)] at heq
    apply hbb
    linear_combination -heq + b * hz
  have hA : 1 + b * x^n ≠ 0 := by
    intro hz
    have hne : x^(2*n-1) * (b + x^n)^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hB)
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at heq
    exact hne heq.symm
  exact ⟨hx0, by simpa [A] using hA, by simpa [B] using hB⟩

private lemma comp_pow_ne_zero (q : K[X]) (hq : q ≠ 0) {n : ℕ} (hn : 0 < n) :
    q.comp (X ^ n) ≠ 0 := by
  intro hz
  obtain h | ⟨_, h⟩ := comp_eq_zero_iff.mp hz
  · exact hq h
  · have h := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_C] at h
    omega

private lemma pow_rootMultiplicity (q : K[X]) (hq : q ≠ 0) (x : K) (m : ℕ) :
    (q^m).rootMultiplicity x = m * q.rootMultiplicity x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

private lemma simple_power (n : ℕ) (x : K) (hn : 0 < n) (hcast : (n : K) ≠ 0) (hx : x ≠ 0) :
    (X^n - C (x^n)).rootMultiplicity x = 1 := by
  let p : K[X] := X^n - C (x^n)
  change p.rootMultiplicity x = 1
  have hp : p ≠ 0 := X_pow_sub_C_ne_zero hn _
  have hroot : p.IsRoot x := by simp [p, IsRoot]
  have hlow := (rootMultiplicity_pos hp).mpr hroot
  apply le_antisymm _ (by omega)
  by_contra! hmore
  have hd := isRoot_iterate_derivative_of_lt_rootMultiplicity (p := p) (n := 1) hmore
  have hz : (n : K) * x^(n-1) = 0 := by
    change (derivative p).IsRoot x at hd
    simpa only [p, IsRoot, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
      eval_mul, eval_C, eval_pow, eval_X] using hd
  exact (mul_ne_zero hcast (pow_ne_zero _ hx)) hz

private lemma comp_pow_rootMultiplicity (q : K[X]) (hq : q ≠ 0) (n : ℕ) (hn : 0 < n)
    (hcast : (n : K) ≠ 0) (x : K) (hx : x ≠ 0) :
    (q.comp (X^n)).rootMultiplicity x = q.rootMultiplicity (x^n) := by
  obtain ⟨r, hr, hr'⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq (x^n)
  have he : q.comp (X^n) = (X^n-C (x^n))^(q.rootMultiplicity (x^n)) * r.comp (X^n) := by
    conv_lhs => rw [hr]
    simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  have hnot : ¬ (r.comp (X^n)).IsRoot x := by
    intro h
    exact hr' (dvd_iff_isRoot.mpr (by simpa [IsRoot, eval_comp] using h))
  have h0 : r.comp (X^n) ≠ 0 := fun hz => hnot (by simp [hz, IsRoot])
  rw [he, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_pow_sub_C_ne_zero hn _)) h0),
    pow_rootMultiplicity _ (X_pow_sub_C_ne_zero hn _),
    simple_power n x hn hcast hx, rootMultiplicity_eq_zero hnot, mul_one, add_zero]

private lemma rootMultiplicity_degree (p : K[X]) (hp : p ≠ 0) (x : K) :
    p.rootMultiplicity x ≤ p.natDegree := by
  have h := natDegree_le_of_dvd (p.pow_rootMultiplicity_dvd x) hp
  simpa [natDegree_pow, natDegree_X_sub_C] using h

private lemma D_helper (n : ℕ) (b x : K) (hn : 2 < n) (hbb : b ^ 2 ≠ 1)
    (hx : (D n b).IsRoot x) (hm : 2 ≤ (D n b).rootMultiplicity x) :
    E n b |>.IsRoot (x ^ n) := by
  obtain ⟨hx0, _, hB⟩ := D_root_data n b x hn hbb hx
  have hderiv := isRoot_iterate_derivative_of_lt_rootMultiplicity
    (p := D n b) (n := 1) (show 1 < (D n b).rootMultiplicity x by omega)
  have hdz : (D n b).derivative.eval x = 0 := by simpa [IsRoot] using hderiv
  have heq := congrArg (eval x) (euler_identity n b hn)
  have heq' : -(x^(2*n-1) * (B n b).eval x ^ 2) * (E n b).eval (x^n) = 0 := by
    have hxz : (D n b).eval x = 0 := hx
    simpa [ed, hdz, hxz, eval_comp] using heq.symm
  exact (mul_eq_zero.mp heq').resolve_left (neg_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hB)))

private lemma D_root_key (n : ℕ) (b x y : K) (hn : 2 < n) (hbb : b ^ 2 ≠ 1)
    (hx : (D n b).IsRoot x) (hy : (D n b).IsRoot y) (hxy : x^n = y^n) : x = y := by
  have key (z : K) (hz : (D n b).IsRoot z) :
      z * (1 + b * z^n)^2 = (z^n)^2 * (b + z^n)^2 := by
    have heq : (1 + b * z^n)^2 = z^(2*n-1) * (b + z^n)^2 := by
      apply sub_eq_zero.mp
      simpa [IsRoot, D, A, B] using hz
    have hc : z * z^(2*n-1) = (z^n)^2 := by
      rw [← pow_succ', ← pow_mul]
      congr 1
      omega
    rw [heq, ← mul_assoc, hc]
  have hxA : 1 + b*x^n ≠ 0 := by
    simpa [A] using (D_root_data n b x hn hbb hx).2.1
  apply mul_right_cancel₀ (pow_ne_zero 2 hxA)
  rw [key x hx, hxy]
  exact (key y hy).symm


private lemma D_rootMultiplicity (n : ℕ) (b x : K) (hn : 2 < n)
    (hb : b ≠ 0) (hbb : b ^ 2 ≠ 1) (hx : (D n b).IsRoot x) :
    (D n b).rootMultiplicity x ≤ 3 := by
  by_contra! hm
  obtain ⟨hx0, hA, hB⟩ := D_root_data n b x hn hbb hx
  have hcast : (n : K) ≠ 0 := by
    intro hz
    have he : (E n b).eval (x^n) = 0 := D_helper n b x hn hbb hx (by omega)
    have heval : (E n b).eval (x^n) = -((1 + b * x^n) * (b + x^n)) := by
      simp [E, hz, A, B]
      ring
    rw [heval, neg_eq_zero] at he
    have he' : (1 + b * x^n) * (b + x^n) = 0 := he
    exact (mul_ne_zero (by simpa [A] using hA) (by simpa [B] using hB)) he'
  let t : K[X] := X - C x
  have h4 : t^4 ∣ D n b := (le_rootMultiplicity_iff (D_ne_zero n b hn)).mp hm
  have h3 : t^3 ∣ D n b := (pow_dvd_pow t (by decide : 3 ≤ 4)).trans h4
  have hderiv : t^3 ∣ ed (D n b) := by
    unfold ed
    exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h4) X
  have hc := dvd_sub
    (dvd_mul_of_dvd_right hderiv (A n b * B n b))
    (dvd_mul_of_dvd_right h3 (C 2 * ed (A n b) * B n b))
  rw [euler_identity n b hn] at hc
  let G : K[X] := -(X ^ (2*n-1) * B n b ^ 2)
  let Q : K[X] := (E n b).comp (X ^ n)
  have hG : ¬ G.IsRoot x := by
    change G.eval x ≠ 0
    simp only [G, eval_neg, eval_mul, eval_pow, eval_X]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hB))
  have hG0 : G ≠ 0 := fun hz => hG (by simp [hz, IsRoot])
  have hE0 := E_ne_zero n b hb hbb
  have hQ0 : Q ≠ 0 := comp_pow_ne_zero _ hE0 (by omega)
  have hgq := mul_ne_zero hG0 hQ0
  have hcount : 3 ≤ (G*Q).rootMultiplicity x :=
    (le_rootMultiplicity_iff hgq).mpr hc
  rw [rootMultiplicity_mul hgq, rootMultiplicity_eq_zero hG, zero_add] at hcount
  unfold Q at hcount
  rw [comp_pow_rootMultiplicity _ hE0 n (by omega) hcast x hx0] at hcount
  exact (not_le_of_gt (show (E n b).natDegree < 3 by
    exact lt_of_le_of_lt (E_degree n b) (by decide))) (hcount.trans
    (rootMultiplicity_degree _ hE0 _))

private lemma not_square_alg_closed [IsAlgClosed K] (n : ℕ) (b : K)
    (hn : 2 < n) (hb : b ≠ 0) (hbb : b^2 ≠ 1) :
    ¬ IsSquare ((1-X)*D n b : K[X]) := by
  classical
  rintro ⟨p, hp⟩
  have hD := D_ne_zero n b hn
  have hF : (1-X)*D n b ≠ 0 :=
    mul_ne_zero (fun h => X_ne_C (1 : K) (sub_eq_zero.mp h).symm) hD
  have hP : p*p ≠ 0 := hp ▸ hF
  let roots := (D n b).roots.toFinset
  have hroot {x : K} (hx : x ∈ roots) : (D n b).IsRoot x :=
    (mem_roots hD).mp (Multiset.mem_toFinset.mp hx)
  have hdouble {x : K} (hx : x ∈ roots.erase 1) : 2 ≤ (D n b).rootMultiplicity x := by
    have hne := Finset.ne_of_mem_erase hx
    have hz : ¬ (1-X : K[X]).IsRoot x := by
      intro hz
      have he : 1-x = 0 := by simpa [IsRoot] using hz
      exact hne (sub_eq_zero.mp he).symm
    have hc : ((1-X)*D n b).rootMultiplicity x = (p*p).rootMultiplicity x :=
      congrArg (rootMultiplicity x) hp
    rw [rootMultiplicity_mul hF, rootMultiplicity_mul hP, rootMultiplicity_eq_zero hz,
      zero_add] at hc
    have hpos := (rootMultiplicity_pos hD).mpr (hroot (Finset.mem_of_mem_erase hx))
    omega
  have hdistinct : (roots.erase 1).card ≤ (E n b).roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun x : K => x^n)
    · intro x hx
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots (E_ne_zero n b hb hbb)).mpr
      exact D_helper n b x hn hbb (hroot (Finset.mem_of_mem_erase hx)) (hdouble hx)
    · intro x hx y hy exy
      exact D_root_key n b x y hn hbb (hroot (Finset.mem_of_mem_erase hx))
        (hroot (Finset.mem_of_mem_erase hy)) exy
  have hEC : (E n b).roots.toFinset.card ≤ 2 :=
    ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (E_degree n b)
  have hC : roots.card ≤ 3 := by
    have h := hdistinct.trans hEC
    by_cases h1 : (1 : K) ∈ roots
    · have hh := Finset.card_erase_add_one h1
      omega
    · rw [Finset.erase_eq_of_notMem h1] at h
      omega
  have hweight : (D n b).roots.card ≤ 3 * roots.card := calc
    (D n b).roots.card = ∑ x ∈ roots, (D n b).roots.count x := by
      symm
      exact Multiset.toFinset_sum_count_eq _
    _ ≤ ∑ _ ∈ roots, 3 := by
      apply Finset.sum_le_sum
      intro x hx
      rw [count_roots]
      exact D_rootMultiplicity n b x hn hb hbb (hroot hx)
    _ = _ := by simp [mul_comm]
  have hdegree := (IsAlgClosed.splits (D n b)).natDegree_eq_card_roots
  rw [D_degree n b hn] at hdegree
  omega


open OMA.S_mo_245085

private lemma factor_polyF (n : ℕ) (b : K) (hn : 2 < n) :
    polyF n b = (1-X)*D n b := by
  have h₂ : (X : K[X]) ^ (2*n) = (X^n)^2 := by rw [← pow_mul]; congr 1; omega
  have h₃ : (X : K[X]) ^ (3*n-1) = X^(2*n-1) * X^n := by
    rw [← pow_add]
    congr 1
    omega
  have h₄ : (X : K[X]) ^ (4*n-1) = X^(2*n-1) * (X^n)^2 := by
    rw [← h₂, ← pow_add]
    congr 1
    omega
  have h₃s : (X : K[X]) ^ (3*n) = (X^(2*n-1) * X^n) * X := by
    rw [← h₃, ← pow_succ]
    congr 1
    omega
  have h₄s : (X : K[X]) ^ (4*n) = (X^(2*n-1) * (X^n)^2) * X := by
    rw [← h₄, ← pow_succ]
    congr 1
    omega
  have hrel : (X^n : K[X])^2 = X^(2*n-1) * X := by
    rw [← h₂, ← pow_succ]
    congr 1
    omega
  unfold polyF D A B
  rw [pow_succ _ n, pow_succ _ (2*n), h₂, h₃, h₄, h₃s, h₄s]
  simp only [map_mul, map_pow, map_ofNat]
  linear_combination (C b)^2 * hrel

private lemma not_square (n : ℕ) (b : K) (hn : 2 < n)
    (hb : b ≠ 0) (hbb : b^2 ≠ 1) : ¬ IsSquare (polyF n b) := by
  rintro ⟨p, hp⟩
  let f := algebraMap K (AlgebraicClosure K)
  have hbs : f b ≠ 0 := by exact fun h => hb (f.injective (h.trans f.map_zero.symm))
  have hbbs : f b ^ 2 ≠ 1 := by
    intro h
    apply hbb
    apply f.injective
    simpa using h
  apply not_square_alg_closed n (f b) hn hbs hbbs
  rw [← factor_polyF n (f b) hn]
  refine ⟨p.map f, ?_⟩
  have h := congrArg (Polynomial.map f) hp
  have h2 : f (2 : K) = 2 := map_ofNat f 2
  simpa [polyF, h2] using h

end OMA_Sparse245085

theorem OMA.solution : type_of% @OMA.S_mo_245085.main := by
  intro p hp K _ _ n hn b hb hb1 hbn
  apply OMA_Sparse245085.not_square n b hn hb
  intro hbb
  have h : (b-1)*(b+1) = 0 := by linear_combination hbb
  rcases mul_eq_zero.mp h with h | h
  · exact hb1 (sub_eq_zero.mp h)
  · exact hbn (eq_neg_of_add_eq_zero_left h)
