import OMAStatements.S_oeis_a004981
-- Credit: @LordMike. Shortened from the proof by @AttaQ.
open Finset Nat


namespace A004981Proof

open OMA.S_oeis_a004981

/-- Modulo any odd modulus one can translate the progression to four times consecutive integers. -/
private theorem shifted_progression (d t : ℕ) (ht : 1 ≡ 4*t [MOD d]) (n : ℕ) :
    (∏ k ∈ range n, (4*k+1)) ≡ 4^n * t.ascFactorial n [MOD d] := by
  induction n with
  | zero => simp [ModEq]
  | succ n ih =>
    rw [prod_range_succ, pow_succ, ascFactorial_succ]
    have hterm : 4*n+1 ≡ 4*(t+n) [MOD d] := by
      simpa only [mul_add, add_comm (4*t)] using ht.add_left (4*n)
    convert ih.mul hterm using 1
    ring

theorem factorial_dvd_numerator (n : ℕ) :
    n.factorial ∣ 2^n * ∏ k ∈ range n, (4*k+1) := by
  let d := ordCompl[2] n.factorial
  have hodd : Odd d := by
    rw [← not_even_iff_odd, even_iff_two_dvd]
    exact not_dvd_ordCompl prime_two n.factorial_ne_zero
  obtain ⟨r,hr⟩ := hodd
  let t := (r+1)^2
  have ht : 1 ≡ 4*t [MOD d] := by
    have h : 4*t = 1 + (d+2)*d := by dsimp [t]; rw [hr]; ring
    rw [h, modEq_add_mul_modulus_iff]
  have hfac : d ∣ t.ascFactorial n :=
    (ordCompl_dvd n.factorial 2).trans (t.factorial_dvd_ascFactorial n)
  have hd : d ∣ ∏ k ∈ range n, (4*k+1) :=
    modEq_zero_iff_dvd.mp ((shifted_progression d t ht n).trans
      (modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hfac _)))
  have htwo : ordProj[2] n.factorial ∣ 2^n := by
    apply pow_dvd_pow
    simpa using factorization_factorial_le_div_pred prime_two n
  simpa only [d,ordProj_mul_ordCompl_eq_self] using mul_dvd_mul htwo hd

/-- Least lift coefficient putting a residue in the progression 1 modulo 4. -/
private def shift (r : ℕ) : ℕ := (5 - r % 4) % 4

private abbrev numeratorUnits (p j : ℕ) := ∏ r ∈ Ico 1 p, (r + (4*j + shift r)*p)
private abbrev denominatorUnits (p j : ℕ) := ∏ r ∈ Ico 1 p, (r + j*p)

/-- An injective change of variable preserving a finite set permutes its factors. -/
private theorem prod_reindex_self (s : Finset ℕ) (idx f : ℕ → ℕ)
    (hmaps : ∀ r ∈ s, idx r ∈ s) (hinj : Set.InjOn idx (s : Set ℕ)) :
    (∏ r ∈ s, f (idx r)) = ∏ r ∈ s, f r := by
  have hi : s.image idx = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr hmaps) (Finset.card_image_of_injOn hinj).ge
  calc
    _ = ∏ x ∈ s.image idx, f x := (prod_image hinj).symm
    _ = _ := by rw [hi]

/-- Lift a residue to the unique number congruent to one mod four in the block. -/
theorem numerator_block (p j : ℕ) (hp : p.Prime) (hp4 : p ≡ 1 [MOD 4]) :
    (∏ k ∈ range p, (4*(p*j+k)+1)) =
      p*(4*j+1) * ∏ r ∈ Ico 1 p, (r+(4*j+shift r)*p) := by
  change p%4 = 1 at hp4
  let lift (r : ℕ) := r + shift r*p
  let idx (r : ℕ) := lift r / 4
  have hl (r : ℕ) : 4*idx r+1 = lift r := by
    have h : lift r % 4 = 1 := by
      dsimp [lift, shift]
      rw [add_mod, mul_mod, hp4]
      have hr := mod_lt r (by decide : 0 < 4)
      omega
    dsimp [idx]
    omega
  have hmaps (r : ℕ) (hr : r ∈ range p) : idx r ∈ range p := by
    simp only [mem_range] at *
    have hb : shift r*p ≤ 3*p := mul_le_mul_right p (by unfold shift; omega)
    dsimp [idx,lift]
    omega
  have hinj : Set.InjOn idx ((range p : Finset ℕ) : Set ℕ) := by
    intro u hu v hv he
    have hh : lift u = lift v := by rw [← hl u, ← hl v, he]
    have hm := congrArg (fun x => x % p) hh
    simpa [lift, add_mul_mod_self_right, mod_eq_of_lt (mem_range.mp hu),
      mod_eq_of_lt (mem_range.mp hv)] using hm
  calc
    _ = ∏ r ∈ range p, (4*(p*j+idx r)+1) :=
      (prod_reindex_self (range p) idx (fun k => 4*(p*j+k)+1) hmaps hinj).symm
    _ = ∏ r ∈ range p, (r+(4*j+shift r)*p) := by
      apply prod_congr rfl
      intro r _
      have h := hl r
      dsimp [lift] at h
      nlinarith
    _ = _ := by
      rw [prod_range_eq_mul_Ico _ hp.pos]
      congr 1
      simp [shift, mul_comm]

/-- The even and odd residues select the even representatives in the doubled block. -/
theorem doubled_residues (p : ℕ) (hp : p.Prime) (hp4 : p ≡ 1 [MOD 4]) :
    2^(p-1) * (∏ r ∈ Ico 1 p, r) =
      ∏ r ∈ Ico 1 p, (r + (r%2)*p) := by
  change p%4 = 1 at hp4
  have hp2 : p%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  let lift (r : ℕ) := r+(r%2)*p
  let idx (r : ℕ) := lift r/2
  have hl (r : ℕ) : 2*idx r=lift r := by
    have h : lift r % 2 = 0 := by
      dsimp [lift]
      rw [add_mod, mul_mod, hp2]
      omega
    dsimp [idx]
    omega
  have hmaps (r : ℕ) (hr : r ∈ Ico 1 p) : idx r ∈ Ico 1 p := by
    simp only [mem_Ico] at *
    have hb : (r%2)*p ≤ 1*p := mul_le_mul_right p (by omega)
    have h := hl r
    dsimp [lift] at h
    omega
  have hinj : Set.InjOn idx ((Ico 1 p : Finset ℕ) : Set ℕ) := by
    intro u hu v hv he
    have hh : lift u = lift v := by rw [← hl u, ← hl v, he]
    have hm := congrArg (fun x => x%p) hh
    simpa [lift, add_mul_mod_self_right, mod_eq_of_lt (mem_Ico.mp hu).2,
      mod_eq_of_lt (mem_Ico.mp hv).2] using hm
  calc
    _ = ∏ r ∈ Ico 1 p, (2*r) := by
      rw [prod_mul_distrib]
      simp
    _ = ∏ r ∈ Ico 1 p, (2*idx r) :=
      (prod_reindex_self (Ico 1 p) idx (fun k => 2*k) hmaps hinj).symm
    _ = _ := prod_congr rfl (fun r _ => hl r)

/-- The four lifts of paired nonzero residues contribute only their total
difference of weights to the first-order term. -/
private theorem four_lifts (p r a b c d : ℤ) :
    (r+a*p)*(r+b*p)*((-r+c*p)*(-r+d*p)) ≡
    r^4 + (a+b-c-d)*r^3*p [ZMOD p^2] := by
  have expand (x u v : ℤ) :
      (x+u*p)*(x+v*p) ≡ x^2+x*(u+v)*p [ZMOD p^2] :=
    Int.modEq_iff_dvd.mpr ⟨-(u*v), by ring⟩
  apply ((expand r a b).mul (expand (-r) c d)).trans
  exact Int.modEq_iff_dvd.mpr ⟨r^2*(a+b)*(c+d), by ring⟩

private theorem product_by_pairs (p : ℕ) (hp4 : p % 4 = 1) (f : ℕ → ℕ) :
    ∏ r ∈ Ico 1 p, f r =
      ∏ r ∈ Icc 1 (p/2), f r * f (p-r) := by
  let lo := Icc 1 (p/2)
  let hi := Ico (p/2+1) p
  have cover : Ico 1 p = lo ∪ hi := by
    ext x
    simp [lo, hi]
    omega
  have sep : Disjoint lo hi := disjoint_left.mpr (by
    intro x h₁ h₂
    simp [lo, hi] at h₁ h₂
    omega)
  have reflect : (∏ r ∈ lo, f (p-r)) = ∏ t ∈ hi, f t := by
    apply prod_bij (fun r _ => p-r)
    · intro r hr
      simp [lo, hi] at *
      omega
    · intro r hr s hs h
      simp [lo] at hr hs
      omega
    · intro t ht
      simp [hi] at ht
      refine ⟨p-t, ?_, by omega⟩
      simp [lo]
      omega
    · intros
      rfl
  rw [cover, prod_union sep, ← reflect, prod_mul_distrib]

theorem paired_products (p j : ℕ) (_hp : p.Prime) (hp4 : p ≡ 1 [MOD 4]) :
    (∏ r ∈ Ico 1 p, (r+(4*j+shift r)*p)*(r+(r%2)*p)) ≡
    (∏ r ∈ Ico 1 p, (r+j*p)*r) [MOD p^2] := by
  change p % 4 = 1 at hp4
  rw [product_by_pairs p hp4, product_by_pairs p hp4]
  apply ModEq.prod
  intro r hr
  obtain ⟨hpos, hhalf⟩ := mem_Icc.mp hr
  have hle : r ≤ p := by omega
  have w : shift r + r%2 = shift (p-r) + (p-r)%2 := by unfold shift; omega
  let a := (4*j+shift r : ℕ)
  let b := r%2
  let c := (4*j+shift (p-r) : ℕ)
  let d := (p-r)%2
  have hab : (a : ℤ)+b=c+(d : ℤ) := by
    exact_mod_cast (show a+b=c+d by dsimp [a,b,c,d]; omega)
  apply Int.natCast_modEq_iff.mp
  push_cast [cast_sub hle]
  have hn := four_lifts p r a b ((c:ℤ)+1) ((d:ℤ)+1)
  have hd := four_lifts p r j 0 ((j:ℤ)+1) 1
  have match_terms :
      (a:ℤ)+b-((c:ℤ)+1)-((d:ℤ)+1) = (j:ℤ)+0-((j:ℤ)+1)-1 := by omega
  rw [match_terms] at hn
  convert hn.trans hd.symm using 1 <;> try simp only [a, b, c, d]
  all_goals
    push_cast [cast_sub hle]
    ring

private def progression (n : ℕ) := ∏ k ∈ range n, (4*k+1)

private theorem all_numerator_blocks (p n : ℕ) (hp : p.Prime) (hp4 : p ≡ 1 [MOD 4]) :
    progression (p*n) = p^n * progression n * ∏ j ∈ range n, numeratorUnits p j := by
  induction n with
  | zero => simp [progression]
  | succ n ih =>
    have step : progression (p*n+p) = progression (p*n) * (p*(4*n+1)*numeratorUnits p n) :=
      (prod_range_add (fun k => 4*k+1) (p*n) p).trans
        (congrArg (progression (p*n) * ·) (numerator_block p n hp hp4))
    rw [mul_succ, step, ih, prod_range_succ, pow_succ,
      show progression (n+1) = progression n * (4*n+1) by exact prod_range_succ _ n]
    ring

private theorem denominator_block (p j : ℕ) (hp : 0 < p) :
    (p*j+1).ascFactorial p = denominatorUnits p j * (p*(j+1)) := by
  obtain ⟨k,rfl⟩ := exists_eq_succ_of_ne_zero hp.ne'
  rw [ascFactorial_eq_prod_range, prod_range_succ]
  unfold denominatorUnits
  rw [prod_Ico_eq_prod_range]
  congr 1
  · apply prod_congr rfl
    intro r _
    ring
  · simp only [succ_eq_add_one]; ring

private theorem all_denominator_blocks (p n : ℕ) (hp : 0 < p) :
    (p*n).factorial = p^n * n.factorial * ∏ j ∈ range n, denominatorUnits p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_succ, ← factorial_mul_ascFactorial, ih, denominator_block p n hp,
      pow_succ, factorial_succ, prod_range_succ]
    ring

/-- Cancel the common factors exactly before taking either side modulo p squared. -/
theorem cross_product (p n : ℕ) (hp : p.Prime) (hp4 : p ≡ 1 [MOD 4]) :
    a (p*n) * (∏ j ∈ range n, denominatorUnits p j) =
      a n * (∏ j ∈ range n, 2^(p-1)*numeratorUnits p j) := by
  have ha (k : ℕ) : a k * k.factorial = 2^k * progression k :=
    Nat.div_mul_cancel (factorial_dvd_numerator k)
  have split_exp : p*n = n+(p-1)*n := by
    conv_lhs => rw [show p = 1+(p-1) by have := hp.pos; omega, add_mul, one_mul]
  have hpow : 2^(p*n) = 2^n*(2^(p-1))^n := by rw [split_exp, pow_add, pow_mul]
  have hprod : (∏ j ∈ range n, 2^(p-1)*numeratorUnits p j) =
      (2^(p-1))^n * ∏ j ∈ range n, numeratorUnits p j := by simp [prod_mul_distrib]
  apply eq_of_mul_eq_mul_right (show 0 < p^n*n.factorial by exact mul_pos (pow_pos hp.pos _) n.factorial_pos)
  calc
    _ = a (p*n) * (p*n).factorial := by rw [all_denominator_blocks p n hp.pos]; ring
    _ = 2^(p*n) * progression (p*n) := ha _
    _ = (2^n * progression n) * ((2^(p-1))^n * (∏ j ∈ range n, numeratorUnits p j) * p^n) := by
      rw [hpow, all_numerator_blocks p n hp hp4]; ring
    _ = _ := by rw [← ha n, hprod]; ring

private theorem coprime_residue {p r : ℕ} (hp : p.Prime) (hr : r ∈ Ico 1 p) :
    p.Coprime r := by
  obtain ⟨hpos,hlt⟩ := mem_Ico.mp hr
  exact hp.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hpos hlt)

private theorem one_block (p j : ℕ) (hp : p.Prime) (hp4 : p ≡ 1 [MOD 4]) :
    2^(p-1) * numeratorUnits p j ≡ denominatorUnits p j [MOD p^2] := by
  have h := paired_products p j hp hp4
  simp only [prod_mul_distrib] at h
  rw [← doubled_residues p hp hp4] at h
  apply ModEq.cancel_right_of_coprime
      (Coprime.pow_left 2 (Coprime.prod_right (fun r hr => coprime_residue hp hr)))
  simpa only [numeratorUnits, denominatorUnits, mul_assoc, mul_left_comm, mul_comm] using h

private theorem full_congruence (p n : ℕ) (hp : p.Prime) (hp4 : p ≡ 1 [MOD 4]) :
    a (p*n) ≡ a n [MOD p^2] := by
  have blocks (k : ℕ) : (∏ j ∈ range k, 2^(p-1) * numeratorUnits p j) ≡
      (∏ j ∈ range k, denominatorUnits p j) [MOD p^2] := by
    induction k with
    | zero => simpa only [prod_range_zero] using (ModEq.rfl : 1 ≡ 1 [MOD p^2])
    | succ k ih =>
      rw [prod_range_succ, prod_range_succ]
      exact ih.mul (one_block p k hp hp4)
  have units : p.Coprime (∏ j ∈ range n, denominatorUnits p j) := by
    apply Coprime.prod_right
    intro j _
    apply Coprime.prod_right
    intro r hr
    exact (coprime_add_mul_right_right p r j).mpr (coprime_residue hp hr)
  apply ModEq.cancel_right_of_coprime (units.pow_left 2)
  rw [cross_product p n hp hp4]
  exact ModEq.rfl.mul (blocks n)

end A004981Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a004981.main := by
  intro p n hp hp4 _
  exact A004981Proof.full_congruence p n hp hp4
