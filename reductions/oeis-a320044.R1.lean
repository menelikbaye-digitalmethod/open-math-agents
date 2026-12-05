import OMAStatements.S_oeis_a320044

/-!
Wilson’s theorem gives the cubic and fifth-power parities. For the sixth powers,
cubing permutes the sign classes and exactly half of the square values lie in
each half of the residue interval. Only the cubic lower bound remains, after
a finite check below 256 and a split according to whether minus one is a square.
-/

namespace OMA.R_oeis_a320044_R1
open Finset
open OMA.S_oeis_a320044

private theorem repr_ne {p m : ℕ} [Fact p.Prime] (hm : p = 2*m+1) (i : Fin m) :
    ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro he
  have hi := i.isLt
  have hval := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

private theorem repr_eq {p m : ℕ} [Fact p.Prime] (hm : p = 2*m+1)
    {i j : Fin m} (h : ((i.val + 1 : ℕ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p)) :
    i = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact Fin.ext (by omega)

private theorem repr_not_neg {p m : ℕ} [Fact p.Prime] (hm : p = 2*m+1) (i j : Fin m) :
    ((i.val + 1 : ℕ) : ZMod p) ≠ -((j.val + 1 : ℕ) : ZMod p) := by
  intro h
  have hs := eq_neg_iff_add_eq_zero.mp h
  rw [← Nat.cast_add] at hs
  have hi := i.isLt
  have hj := j.isLt
  have hval := congrArg ZMod.val hs
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

/-- Fold nonzero residues into the lower half. Injectivity up to sign gives a permutation. -/
private theorem folded_perm {p m : ℕ} [Fact p.Prime] (hm : p = 2*m+1)
    (f : Fin m → ZMod p) (hnz : ∀ i, f i ≠ 0)
    (hinj : ∀ i j, f i = f j ∨ f i = -f j → i = j) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i,
      (((σ i).val + 1 : ℕ) : ZMod p) = if p < 2 * (f i).val then -f i else f i := by
  let v (i : Fin m) := (f i).val
  have vb (i : Fin m) : 0 < v i ∧ v i < p := by
    exact ⟨Nat.pos_of_ne_zero (fun h => hnz i (ZMod.val_injective p (h.trans ZMod.val_zero.symm))),
      ZMod.val_lt _⟩
  let fold (i : Fin m) : Fin m :=
    ⟨(if p < 2 * v i then p - v i else v i) - 1, by
      obtain ⟨_, _⟩ := vb i
      split_ifs <;> omega⟩
  have hfold (i : Fin m) :
      (((fold i).val + 1 : ℕ) : ZMod p) = if p < 2 * v i then -f i else f i := by
    obtain ⟨hv0, hvp⟩ := vb i
    have hval : ((v i : ℕ) : ZMod p) = f i := ZMod.natCast_zmod_val _
    by_cases h : p < 2*v i
    · rw [if_pos h]
      have he : (fold i).val + 1 = p - v i := by dsimp [fold]; rw [if_pos h]; omega
      rw [he, Nat.cast_sub hvp.le, ZMod.natCast_self, zero_sub, hval]
    · rw [if_neg h]
      have he : (fold i).val + 1 = v i := by dsimp [fold]; rw [if_neg h]; omega
      rw [he, hval]
  have hi : Function.Injective fold := by
    intro i j h
    apply hinj i j
    have e := (hfold i).symm.trans
      ((congrArg (fun z : Fin m => ((z.val+1 : ℕ) : ZMod p)) h).trans (hfold j))
    split_ifs at e
    · exact Or.inl (neg_injective e)
    · exact Or.inr (neg_eq_iff_eq_neg.mp e)
    · exact Or.inr e
    · exact Or.inl e
  exact ⟨Equiv.ofBijective fold (Finite.injective_iff_bijective.mp hi), hfold⟩

private theorem pow_inj {p e : ℕ} [Fact p.Prime] (he : e.Coprime (p - 1))
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ^ e = y ^ e) : x = y := by
  have h1 : orderOf (x/y) ∣ e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
  have h2 : orderOf (x/y) ∣ p - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hx hy)
  have h3 : orderOf (x/y) = 1 := by
    simpa [he.gcd_eq_one] using Nat.dvd_gcd h1 h2
  exact (div_eq_one_iff_eq hy).mp (orderOf_eq_one_iff.mp h3)

private theorem folded_power {p m e : ℕ} [Fact p.Prime] (hm : p = 2*m+1)
    (hodd : Odd e) (hcop : e.Coprime (p-1)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i,
      (((σ i).val + 1 : ℕ) : ZMod p) =
        if p < 2 * (((i.val + 1 : ℕ) : ZMod p) ^ e).val then
          -((i.val + 1 : ℕ) : ZMod p) ^ e else ((i.val + 1 : ℕ) : ZMod p) ^ e := by
  apply folded_perm hm (fun i => ((i.val+1 : ℕ) : ZMod p)^e) (fun i => pow_ne_zero _ (repr_ne hm i))
  intro i j h
  rcases h with h | h
  · exact repr_eq hm (pow_inj hcop (repr_ne hm i) (repr_ne hm j) h)
  · rw [← hodd.neg_pow] at h
    exact (repr_not_neg hm i j (pow_inj hcop (repr_ne hm i) (neg_ne_zero.mpr (repr_ne hm j)) h)).elim

private theorem cnt_eq {p m : ℕ} [Fact p.Prime] (hm : p = 2*m+1) (e : ℕ) :
    cnt e p =
      (univ.filter (fun i : Fin m => p < 2 * (((i.val+1 : ℕ) : ZMod p) ^ e).val)).card := by
  unfold cnt
  apply card_bij (fun k hk => (⟨k-1, by have h := (mem_filter.mp hk).2; omega⟩ : Fin m))
  · intro k hk
    obtain ⟨_, hpos, _, hgt⟩ := mem_filter.mp hk
    simp only [mem_filter, mem_univ, true_and, Nat.sub_add_cancel (by omega : 1 ≤ k),
      ← Nat.cast_pow, ZMod.val_natCast]
    exact hgt
  · intro a ha b hb hab
    have h1 := (mem_filter.mp ha).2.1
    have h2 := (mem_filter.mp hb).2.1
    have e := congrArg Fin.val hab
    dsimp at e
    omega
  · intro i hi
    have h1 := (mem_filter.mp hi).2
    have hlt := i.isLt
    refine ⟨i.val+1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, ?_⟩, ?_⟩
    · simpa only [← Nat.cast_pow, ZMod.val_natCast] using h1
    · apply Fin.ext
      simp

/-- Pair the factors in Wilson’s product that are negatives of one another. -/
private theorem half_wilson {p m : ℕ} [Fact p.Prime] (hm : p = 2*m+1) :
    (∏ i : Fin m, ((i.val+1 : ℕ) : ZMod p)) ^ 2 = (-1 : ZMod p) ^ (m+1) := by
  let B := ∏ i : Fin m, ((i.val+1 : ℕ) : ZMod p)
  have hlo : (∏ x ∈ Ico 1 (m+1), (x : ZMod p)) = B := by
    dsimp only [B]
    rw [Finset.prod_Ico_eq_prod_range, show m+1-1 = m by omega,
      Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i+1 : ℕ) : ZMod p))]
    simp only [Nat.add_comm]
  have hhi : (∏ x ∈ Ico (m+1) p, (x : ZMod p)) = (-1 : ZMod p)^m * B := by
    calc
      _ = ∏ i : Fin m, -((i.val+1 : ℕ) : ZMod p) := by
        symm
        refine Finset.prod_bij (fun i _ => p-(i.val+1)) ?_ ?_ ?_ ?_
        · intro i _
          have hi := i.isLt
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        · intro i _ j _ h
          have hi := i.isLt
          have hj := j.isLt
          exact Fin.ext (by omega)
        · intro x hx
          have h := mem_Ico.mp hx
          exact ⟨⟨p-x-1, by omega⟩, mem_univ _, by dsimp; omega⟩
        · intro i _
          have hi := i.isLt
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      _ = ∏ i : Fin m, (-1 : ZMod p) * ((i.val+1 : ℕ) : ZMod p) := by simp only [neg_one_mul]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [B]
  have h := Finset.prod_Ico_consecutive (fun x : ℕ => (x : ZMod p))
    (show 1 ≤ m+1 by omega) (show m+1 ≤ p by omega)
  rw [hlo, hhi, ZMod.prod_Ico_one_prime] at h
  have key : (-1 : ZMod p)^m * B^2 = -1 := by simpa only [pow_two, mul_left_comm] using h
  change B^2 = _
  calc
    B^2 = ((-1 : ZMod p)^m * (-1)^m) * B^2 := by
      rw [← pow_add]
      have he : Even (m+m) := ⟨m, rfl⟩
      rw [he.neg_one_pow, one_mul]
    _ = (-1 : ZMod p)^m * (-1) := by rw [mul_assoc, key]
    _ = _ := (pow_succ _ _).symm

/-- The product of the signs of an odd power permutation. -/
private theorem folded_parity {p m e : ℕ} [Fact p.Prime] (hm : p = 2*m+1)
    (hodd : Odd e) (hcop : e.Coprime (p-1)) :
    (-1 : ZMod p)^(cnt e p) = (-1 : ZMod p)^((m+1)*(e/2)) := by
  obtain ⟨σ, hσ⟩ := folded_power hm hodd hcop
  let b (i : Fin m) : ZMod p := ((i.val+1 : ℕ) : ZMod p)
  let B := ∏ i, b i
  let high (i : Fin m) := p < 2 * (b i ^ e).val
  have hsign : (∏ i : Fin m, if high i then (-1 : ZMod p) else 1) = (-1)^(cnt e p) := by
    rw [cnt_eq hm e, ← Finset.prod_const, Finset.prod_filter]
  have hprod : B^e = (-1 : ZMod p)^(cnt e p) * B := by
    calc
      B^e = ∏ i, b i^e := (Finset.prod_pow _ _ _).symm
      _ = ∏ i, (if high i then -1 else 1) * b (σ i) := by
        apply Finset.prod_congr rfl
        intro i _
        have hf : b (σ i) = if high i then -b i^e else b i^e := hσ i
        rw [hf]
        split_ifs <;> simp
      _ = _ := by rw [Finset.prod_mul_distrib, hsign, Equiv.prod_comp σ b]
  have hb : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => repr_ne hm i
  have he : e = 2*(e/2)+1 := by rw [Nat.odd_iff] at hodd; omega
  have hsplit : B^e = (B^2)^(e/2)*B := by
    conv_lhs => rw [he, pow_succ, pow_mul]
  rw [hsplit] at hprod
  have h := (mul_right_cancel₀ hb hprod).symm
  change (-1 : ZMod p)^(cnt e p) = ((∏ i : Fin m, ((i.val+1 : ℕ) : ZMod p))^2) ^ (e/2) at h
  rwa [half_wilson hm, ← pow_mul] at h

private theorem sign_distinguishes {p m a b : ℕ} [Fact p.Prime]
    (hm : p = 2*m+1) (hmpos : 0 < m) (h : (-1 : ZMod p)^a = (-1 : ZMod p)^b) :
    a % 2 = b % 2 := by
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h'
    have e : (2 : ZMod p) = 0 := by linear_combination -h'
    have v := congrArg ZMod.val e
    change ((2 : ℕ) : ZMod p).val = _ at v
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at v
    omega
  have h' : Even a ↔ Even b := by
    rw [← neg_one_pow_eq_one_iff_even hne, ← neg_one_pow_eq_one_iff_even hne, h]
  rw [Nat.even_iff, Nat.even_iff] at h'
  omega

private theorem filter_perm {m : ℕ} (σ : Equiv.Perm (Fin m))
    (P : Fin m → Prop) [DecidablePred P] :
    (univ.filter (fun i => P (σ i))).card = (univ.filter P).card := by
  simp only [Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if P i then (1 : ℕ) else 0)

private theorem cube_coprime {p : ℕ} (h : p % 6 = 5) : (3 : ℕ).Coprime (p-1) :=
  (Nat.prime_three.coprime_iff_not_dvd).mpr (by omega)

private theorem cubic_parity {p : ℕ} (hp : p.Prime) (hp6 : p % 6 = 5) :
    cnt 3 p % 2 = ((p+1)/6) % 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let m := p / 2
  have hm : p = 2*m+1 := by dsimp [m]; omega
  have hmpos : 0 < m := by dsimp [m]; omega
  have h := sign_distinguishes hm hmpos (folded_parity hm (show Odd 3 by decide) (cube_coprime hp6))
  have he : (m+1)*(3/2) = m+1 := by simp
  rw [he] at h
  dsimp [m] at h
  omega

private theorem fifth_even {p : ℕ} (hp : p.Prime) (hp5 : p % 5 ≠ 1) :
    Even (cnt 5 p) := by
  by_cases h2 : p = 2
  · subst p
    decide
  let : Fact p.Prime := ⟨hp⟩
  let m := p / 2
  have hpodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).2 h2
  have hp2 := hp.two_le
  have hm : p = 2*m+1 := by dsimp [m]; omega
  have hmpos : 0 < m := by dsimp [m]; omega
  have hco : (5 : ℕ).Coprime (p-1) := (Nat.prime_five.coprime_iff_not_dvd).mpr (by omega)
  have h := sign_distinguishes hm hmpos (folded_parity hm (show Odd 5 by decide) hco)
  rw [Nat.even_iff]
  change cnt 5 p % 2 = ((m+1)*2) % 2 at h
  omega

/-- Cubing permutes the sign classes, and a square root of minus one pairs upper and lower squares. -/
private theorem sixth_value {p : ℕ} (hp : p.Prime) (hp12 : p % 12 = 5) :
    cnt 6 p = (p-1)/4 := by
  let : Fact p.Prime := ⟨hp⟩
  let m := p / 2
  have hm : p = 2*m+1 := by dsimp [m]; omega
  let b (i : Fin m) : ZMod p := ((i.val+1 : ℕ) : ZMod p)
  let P (i : Fin m) := p < 2 * (b i ^ 2).val
  obtain ⟨σ, hσ⟩ := folded_power hm (show Odd 3 by decide) (cube_coprime (by omega : p % 6 = 5))
  have hsq (i : Fin m) : b (σ i) ^ 2 = b i ^ 6 := by
    have hf : b (σ i) = if p < 2*(b i^3).val then -b i^3 else b i^3 := hσ i
    rw [hf]
    split_ifs <;> ring
  have h6 : cnt 6 p = (univ.filter P).card := by
    rw [cnt_eq hm 6, ← filter_perm σ P]
    congr 1
    ext i
    simp only [mem_filter]
    change (i ∈ univ ∧ p < 2*(b i^6).val) ↔ (i ∈ univ ∧ P (σ i))
    simp only [P, hsq]
  obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  have hu2 : u^2 = -1 := by simpa only [pow_two] using hu.symm
  have hun : u ≠ 0 := by
    intro he
    simp [he] at hu2
  obtain ⟨τ, hτ⟩ := folded_perm hm (fun i => u*b i)
    (fun i => mul_ne_zero hun (repr_ne hm i)) (by
      intro i j h
      rcases h with h | h
      · exact repr_eq hm (mul_left_cancel₀ hun h)
      · rw [← mul_neg] at h
        exact (repr_not_neg hm i j (mul_left_cancel₀ hun h)).elim)
  have hflip (i : Fin m) : P (τ i) ↔ ¬ P i := by
    have hf : b (τ i) = if p < 2*(u*b i).val then -(u*b i) else u*b i := hτ i
    have hsq' : b (τ i)^2 = -(b i^2) := by
      rw [hf]
      have hmul : (u*b i)^2 = -(b i^2) := by rw [mul_pow, hu2, neg_one_mul]
      split_ifs
      · rw [neg_sq, hmul]
      · exact hmul
    let : NeZero (b i^2) := ⟨pow_ne_zero _ (repr_ne hm i)⟩
    change p < 2*(b (τ i)^2).val ↔ ¬ p < 2*(b i^2).val
    rw [hsq', ZMod.val_neg_of_ne_zero]
    have ht := ZMod.val_lt (b i^2)
    omega
  have hcard : (univ.filter P).card = (univ.filter fun i => ¬ P i).card := by
    calc
      _ = (univ.filter fun i => P (τ i)).card := (filter_perm τ P).symm
      _ = _ := by
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and, hflip]
  have hall := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) P
  rw [← hcard, Finset.card_univ, Fintype.card_fin] at hall
  rw [h6]
  dsimp [m] at hall
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem small_lower : ∀ p : Fin 256, p.val.Prime → p.val % 6 = 5 →
    (p.val+1)/6 ≤ cnt 3 p.val := by decide

/-- The unbounded cubic estimate when minus one is a square. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 256 ≤ p → p % 12 = 5 → (p+1)/6 ≤ cnt 3 p

/-- The unbounded cubic estimate when minus one is a nonsquare. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 256 ≤ p → p % 12 = 11 → (p+1)/6 ≤ cnt 3 p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a320044.main := by
  intro h1 h2
  refine ⟨?_, fun _ => fifth_even, ?_⟩
  · intro p hp hp6
    have hl : (p+1)/6 ≤ cnt 3 p := by
      by_cases hs : p < 256
      · exact small_lower ⟨p, hs⟩ hp hp6
      · by_cases h : p % 12 = 5
        · exact h1 p hp (by omega) h
        · exact h2 p hp (by omega) (by omega)
    refine ⟨hl, ?_⟩
    have hc := cubic_parity hp hp6
    rw [Nat.even_iff]
    omega
  · intro p hp hp12
    rw [sixth_value hp hp12]
    constructor
    · omega
    · rw [Nat.odd_iff]
      omega

end OMA.R_oeis_a320044_R1
