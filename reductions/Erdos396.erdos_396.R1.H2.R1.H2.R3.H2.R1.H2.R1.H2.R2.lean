import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-! Finite congruence counts for retention of upper cofactor digits.
The digit-box and factorial shell estimates below are adapted from @sarrazola,
whose reduction credits @Hankyone and @mijuny. The shift and carry equivalences
are from @proxical in the parent. -/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2
open Finset Filter
open scoped Classical BigOperators
private theorem digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem box_card (p i : ℕ) (hp : 0 < p) (R : ℕ) :
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2, -⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
    rw [mem_range, zero_add, pow_one] at ha1 hb1
    rw [Nat.mod_eq_of_lt ha1] at ha2
    rw [Nat.mod_eq_of_lt hb1] at hb2
    omega
  | succ R ih =>
    have hq : 0 < p ^ (R + 1) := pow_pos hp _
    refine le_trans (card_le_card_of_injOn
      (t := ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p) ×ˢ
          range ((p + 1) / 2))
      (fun c => (c % p ^ (R + 1), c / p ^ (R + 1))) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hc1, hc2, hc3⟩ := mem_filter.mp hc
      rw [mem_range] at hc1
      have hdlt : c / p ^ (R + 1) < p := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ]
        exact hc1
      have htop := hc3 R (mem_range.mpr (Nat.lt_succ_self R))
      rw [Nat.mod_eq_of_lt hdlt] at htop
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩,
        mem_range.mpr (show c / p ^ (R + 1) < (p + 1) / 2 by omega)⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
        exact hc2
      · intro r hr
        rw [mem_range] at hr
        rw [digit_mod p c R (r + 1) (by omega)]
        exact hc3 r (mem_range.mpr (by omega))
    · intro a _ b _ hab
      have h1 : a % p ^ (R + 1) = b % p ^ (R + 1) := congrArg Prod.fst hab
      have h2 : a / p ^ (R + 1) = b / p ^ (R + 1) := congrArg Prod.snd hab
      rw [← Nat.mod_add_div a (p ^ (R + 1)), ← Nat.mod_add_div b (p ^ (R + 1)), h1, h2]
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih

private theorem digits :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ {p n r : ℕ} (hn : nocarry p n),
  2*((n / p^(r+1)) % p) < p := by
  intro nocarry p n r hn
  have h := hn (r+2) (by omega)
  have e := Nat.mod_mul (x := n) (a := p^(r+1)) (b := p)
  rw [show p^(r+2) = p^(r+1)*p by ring] at h
  rw [e] at h
  by_contra! bad
  have t := Nat.mul_le_mul_left (p^(r+1)) bad
  rw [two_mul, Nat.mul_add] at t
  exact (not_le_of_gt h) (t.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)))

private theorem progressive_bound :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ (X A D i p s : ℕ) (hp : p.Prime) (hc : p.Coprime A),
  ((range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)).card ≤
        ((p+1)/2)^s * (X/p^(s+1)+1) := by
  intro nocarry X A D i p s hp hc
  classical
  let q := p^(s+1)
  have hq : 0 < q := pow_pos hp.pos _
  let Box := (range q).filter fun c => c%p=i ∧ ∀ r ∈ range s, 2*((c/p^(r+1))%p)<p
  have hb : Box.card ≤ ((p+1)/2)^s := box_card p i hp.pos s
  trans (Box ×ˢ range (X/q+1)).card
  · apply card_le_card_of_injOn (fun u => ((A*u+D)%q,u/q))
    · intro u hu
      obtain ⟨hlt,hres,hn⟩ := mem_filter.mp hu
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_,?_⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hlt).le))⟩
      · exact (Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : s+1 ≠ 0))).trans hres
      · intro r hr
        rw [show q=p^(s+1) by rfl, digit_mod p _ s (r+1) (by simpa using mem_range.mp hr)]
        exact digits hn
    · intro u _ v _ he
      have hr : A*u+D ≡ A*v+D [MOD q] := congrArg Prod.fst he
      have ht : u/q = v/q := congrArg Prod.snd he
      have ha : A*u ≡ A*v [MOD q] := Nat.ModEq.add_right_cancel' D hr
      have hres := Nat.ModEq.cancel_left_of_coprime (hc.pow_left (s+1)) ha
      have hu := Nat.mod_add_div u q
      have hv := Nat.mod_add_div v q
      change u%q = v%q at hres
      rw [hres,ht] at hu
      exact hu.symm.trans hv
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ hb

private theorem factorial_budget (N : ℕ) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ) * Real.log p ≤ (N:ℝ) * Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ) * Real.log p ≤ (f.factorization p : ℝ) * Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl, Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N/p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N+2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^(f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p:ℝ)*Real.log p := sum_le_sum_of_subset_of_nonneg hP
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N:ℝ)^N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..

private theorem prime_shell (X j : ℕ) (hX : 2 ≤ X) (hj : 1 ≤ j) :
    ∑ p ∈ (Finset.range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j),
      (1:ℝ)/(p:ℝ) ≤ 4 := by
  classical
  let P := (range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j)
  change ∑ p ∈ P, (1:ℝ)/p ≤ 4
  rcases P.eq_empty_or_nonempty with he | hP
  · simp [he]
  let Z := P.max' hP
  have mem {p : ℕ} (h : p ∈ P) := (mem_filter.mp h).2
  have hz := mem (P.max'_mem hP)
  have zpos : 0 < (Z : ℝ) := by exact_mod_cast hz.1.pos
  have lpos : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz.1.one_lt)
  have budget := factorial_budget Z P (fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem hp).1, Nat.dvd_factorial (mem hp).1.pos (P.le_max' p hp), Nat.factorial_ne_zero _⟩)
  have each (p : ℕ) (hp : p ∈ P) : (1:ℝ)/p * (Z * Real.log Z) ≤ 4 * (((Z/p : ℕ):ℝ) * Real.log p) := by
    obtain ⟨prime, _, hlog⟩ := mem hp
    have hpZ : p ≤ Z := P.le_max' p hp
    have sq : Z ≤ p^2 := by
      apply (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp
      calc
        Z^j ≤ X := by simpa only [← hz.2.2] using Nat.pow_log_le_self Z (by omega : X ≠ 0)
        _ ≤ p^(j+1) := by simpa only [← hlog] using (Nat.lt_pow_succ_log_self prime.one_lt X).le
        _ ≤ (p^2)^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right prime.pos (by omega)
    have lp : Real.log Z ≤ 2 * Real.log p := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log zpos (by exact_mod_cast sq : (Z:ℝ) ≤ (p:ℝ)^2))
    have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have floorBound : (Z:ℝ)/p ≤ 2 * ((Z/p : ℕ):ℝ) := by
      apply (div_le_iff₀ pp).mpr
      have hq := Nat.div_pos hpZ prime.pos
      have hm := Nat.mod_lt Z prime.pos
      have hd := Nat.mod_add_div Z p
      exact_mod_cast (show Z ≤ 2 * (Z/p) * p by nlinarith [Nat.mul_le_mul_right p hq])
    calc
      _ = ((Z:ℝ)/p) * Real.log Z := by ring
      _ ≤ (2 * ((Z/p : ℕ):ℝ)) * (2 * Real.log p) := mul_le_mul floorBound lp lpos.le (by positivity)
      _ = _ := by ring
  apply (le_of_mul_le_mul_right · (mul_pos zpos lpos))
  calc
    _ = ∑ p ∈ P, (1:ℝ)/p * (Z * Real.log Z) := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum each
    _ = 4 * ∑ p ∈ P, ((Z/p : ℕ):ℝ) * Real.log p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by norm_num)

private theorem progression_shell_term :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ (X A D i p j : ℕ) (hp : p.Prime) (hb : 17 < p)
      (cop : p.Coprime A) (hj : 2 ≤ j) (hc : p^j ≤ X),
  (((range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)).card : ℝ) ≤
        (2*(X:ℝ)/p)*(10/19:ℝ)^(j-1) := by
  intro nocarry X A D i p j hp hb cop hj hc
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let q := p^(s+1)
  let top := X/q+1
  have hc' : q ≤ X := hc
  have hnat := progressive_bound X A D i p s hp cop
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have htopN : top*q ≤ 2*X := by
    dsimp [top]; rw [Nat.add_mul, one_mul]; linarith [Nat.div_mul_le_self X q]
  have htopR : (top:ℝ)*(p:ℝ)^(s+1) ≤ 2*(X:ℝ) := by exact_mod_cast htopN
  have h19 : 19 ≤ p := by
    by_contra! h
    have : p = 18 := by omega
    subst p; exact (by decide : ¬ Nat.Prime 18) hp
  have hbaseN : 19*((p+1)/2) ≤ 10*p := by omega
  have hbase : (((p+1)/2 : ℕ):ℝ) ≤ (10/19:ℝ)*p := by
    have : (19:ℝ)*(((p+1)/2 : ℕ):ℝ) ≤ 10*p := by exact_mod_cast hbaseN
    linarith
  rw [Nat.succ_sub_one]
  calc
    _ ≤ (((p+1)/2 : ℕ):ℝ)^s * (top:ℝ) := by exact_mod_cast hnat
    _ ≤ ((10/19:ℝ)*p)^s * top := by gcongr
    _ = (top*(p:ℝ)^(s+1)) * ((10/19:ℝ)^s / p) := by
      rw [mul_pow, pow_succ]; field_simp
    _ ≤ (2*(X:ℝ)) * ((10/19:ℝ)^s / p) := by gcongr
    _ = _ := by ring

private theorem progression_tail_bound :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  let progressionTail (X h A D i : ℕ) := (range X).filter fun u => ∃ p : ℕ,
    p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p.Coprime A ∧ (A*u+D)%p=i ∧ nocarry p (A*u+D)
  let M : ℕ := 2431 * Nat.factorial 18
  ∀ (X h A D i : ℕ) (hX : 2 ≤ X) (hh : 2 ≤ h),
  ((progressionTail X h A D i).card : ℝ) ≤ (152/9:ℝ)*X*(10/19:ℝ)^(h-1) := by
  intro nocarry progressionTail M X h A D i hX hh
  let P := fun j => (range (X+1)).filter fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j ∧ p.Coprime A
  let M := fun p => (range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)
  let K := range (X+1)
  let U := fun k => (P (h+k)).biUnion M
  have incl : progressionTail X h A D i ⊆ K.biUnion U := by
    intro x hx
    obtain ⟨hxX,p,hp,hb,hpow,cop,hd,hno⟩ := mem_filter.mp hx
    have hj := Nat.le_log_of_pow_le hp.one_lt hpow
    have hjX := Nat.log_le_self p X
    have hpX : p ≤ X := (Nat.le_self_pow (by omega : h ≠ 0) p).trans hpow
    exact mem_biUnion.mpr ⟨Nat.log p X-h, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hb,by omega,cop⟩,mem_filter.mpr ⟨hxX,hd,hno⟩⟩⟩
  let r : ℝ := 10/19
  have ps (j : ℕ) (hj : 2 ≤ j) : ∑ p ∈ P j, (1:ℝ)/(p:ℝ) ≤ 4 := by
    apply le_trans _ (prime_shell X j hX (by omega))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hm,pr,b,hlog,_⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm,pr,b,hlog⟩
    · intro p _ _
      positivity
  have shell (k : ℕ) : ((U k).card : ℝ) ≤ 8*X*r^(h-1)*r^k := by
    let j := h+k
    have hj : 2 ≤ j := by dsimp [j]; omega
    calc ((U k).card : ℝ) ≤ ∑ p ∈ P j, ((M p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=P j) (t:=M))
      _ ≤ ∑ p ∈ P j, (2*(X:ℝ)*r^(j-1))*(1/(p:ℝ)) := by
        apply sum_le_sum; intro p hm
        obtain ⟨_,hp,hb,he,cop⟩ := mem_filter.mp hm
        have hpow := Nat.pow_log_le_self p (by omega : X ≠ 0)
        rw [he] at hpow
        calc ((M p).card : ℝ) ≤ (2*(X:ℝ)/p)*r^(j-1) := progression_shell_term X A D i p j hp hb cop hj hpow
          _ = _ := by ring
      _ = (2*(X:ℝ)*r^(j-1)) * ∑ p ∈ P j, (1:ℝ)/p := (mul_sum ..).symm
      _ ≤ (2*(X:ℝ)*r^(j-1))*4 := mul_le_mul_of_nonneg_left (ps j hj) (by dsimp [r]; positivity)
      _ = _ := by rw [show j-1 = h-1+k by dsimp [j]; omega, pow_add]; ring
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)).sum_le_tsum K
    (fun i _ => pow_nonneg (by norm_num : 0 ≤ r) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)] at hg
  calc ((progressionTail X h A D i).card : ℝ) ≤ ((K.biUnion U).card : ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ∑ k ∈ K, ((U k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=K) (t:=U))
    _ ≤ ∑ k ∈ K, 8*X*r^(h-1)*r^k := sum_le_sum fun k _ => shell k
    _ = 8*X*r^(h-1)* ∑ k ∈ K, r^k := (mul_sum ..).symm
    _ ≤ 8*X*r^(h-1)*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hg (by dsimp [r]; positivity)
    _ = _ := by dsimp [r]; ring

private theorem coefficient :
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  ∀ (B : ℕ),
  304*(B:ℝ)*(10/19:ℝ)^(depth B-1) ≤ 1/2 := by
  intro depth B
  let l := Nat.log 2 B
  have hb : (B:ℝ) ≤ (2:ℝ)^(l+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le
  have power : (2:ℝ)^l*((10/19:ℝ)^2)^l ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have step : depth B-1=2*l+14 := by rfl
  rw [step,pow_add,pow_mul]
  calc
    _ ≤ 304*((2:ℝ)^(l+1))*(((10/19:ℝ)^2)^l*(10/19:ℝ)^14) := by gcongr
    _ = (608*(10/19:ℝ)^14)*((2:ℝ)^l*((10/19:ℝ)^2)^l) := by rw [pow_succ]; ring
    _ ≤ (608*(10/19:ℝ)^14)*1 := mul_le_mul_of_nonneg_left power (by positivity)
    _ ≤ _ := by norm_num

private theorem eighteen_offsets :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  let progressionTail (X h A D i : ℕ) := (range X).filter fun u => ∃ p : ℕ,
    p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p.Coprime A ∧ (A*u+D)%p=i ∧ nocarry p (A*u+D)
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  ∀ (T B A D : ℕ) (hT : 2 ≤ T),
  2*B*((range 18).biUnion (fun i => progressionTail T (depth B) A D i)).card ≤ T := by
  intro nocarry progressionTail depth T B A D hT
  have bound : (((range 18).biUnion (fun i => progressionTail T (depth B) A D i)).card:ℝ)
      ≤ 18*((152/9:ℝ)*T*(10/19:ℝ)^(depth B-1)) := by
    calc
      _ ≤ ∑ i ∈ range 18, ((progressionTail T (depth B) A D i).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ range 18, (152/9:ℝ)*T*(10/19:ℝ)^(depth B-1) :=
        sum_le_sum (fun i _ => progression_tail_bound T (depth B) A D i hT (by unfold depth; omega))
      _ = _ := by simp
  have hc := mul_le_mul_of_nonneg_right (coefficient B) (Nat.cast_nonneg (α := ℝ) T)
  have hh := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*(B:ℝ))
  exact_mod_cast (show 2*(B:ℝ)*((range 18).biUnion (fun i => progressionTail T (depth B) A D i)).card ≤ T by
    linarith only [hc,hh])


private theorem prime_sparsity :
  ∀ (J : ℕ),
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → J * m.primeCounting ≤ m := by
  intro J
  have hev : ∀ᶠ x : ℝ in atTop, (J:ℝ)*(Nat.primeCounting ⌊x⌋₊:ℝ) ≤ x := by
    filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
      Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4+1)*(J:ℝ)),
      eventually_gt_atTop (1:ℝ)] with x hπ hlog hx
    have hpos := Real.log_pos hx
    have hp := (le_div_iff₀ hpos).mp hπ
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      (J:ℝ)*(Nat.primeCounting ⌊x⌋₊:ℝ)*Real.log x =
          (J:ℝ)*((Nat.primeCounting ⌊x⌋₊:ℝ)*Real.log x) := by ring
      _ ≤ (J:ℝ)*((Real.log 4+1)*x) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ ≤ x*Real.log x := by
        have hy := mul_le_mul_of_nonneg_left hlog (show 0≤x by linarith)
        linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨M, fun m hm => ?_⟩
  have h := hM m hm
  simpa only [Nat.floor_natCast, ←Nat.cast_mul, Nat.cast_le] using h


theorem truncate :
  let NoCarry (p n : ℕ) : Prop := ∀ a : ℕ, 2≤a → 2*(n%p^a)<p^a
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  ∀ {N p n : ℕ} (hp : p.Prime) (hn : n<N),
    forbidden N p n ↔ n%p<18 ∧ NoCarry p n := by
  intro NoCarry forbidden N p n hp hn
  constructor
  · rintro ⟨low,h⟩
    refine ⟨low,fun a ha => ?_⟩
    by_cases near : a≤Nat.log p (2*N)
    · exact h a (mem_Icc.mpr ⟨ha,near⟩)
    · have big : 2*N<p^a := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mp (by omega)
      have := Nat.mod_le n (p^a)
      omega
  · exact fun ⟨low,h⟩ => ⟨low,fun a ha => h a (mem_Icc.mp ha).1⟩

/-- For each prime, the endpoint residue determines its unique shift among the eighteen sites. -/
theorem all_sites :
  let top (N : ℕ) := (range N).filter fun n => 18≤n ∧ ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → 2*(n-i)<p^3 → p≤2*((n-i)/p%p)
  let survivors (N : ℕ) := (top N).filter fun n => ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → p^3≤2*(n-i) →
      ∃ v∈p.digits ((n-i)/p), p≤2*v
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  ∀ {n N : ℕ} (hn : 18≤n) (hN : n<N),
    n∈survivors N ↔ ∀ p : ℕ, p.Prime → 34<p → p≤N → ¬forbidden N p n := by
  intro top survivors forbidden n N hn hN
  let NoCarry (p n : ℕ) : Prop := ∀ a : ℕ, 2≤a → 2*(n%p^a)<p^a
  have shift {p i : ℕ} (hi : i<18) (hb : 34<p) (dv : p∣n-i) (a : ℕ) (ha : 0<a) :
      (p^a≤2*(n%p^a)) ↔ p^a≤2*((n-i)%p^a) := by
    simpa [Nat.sub_add_cancel (show i≤n by omega)] using OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.shift_carry_pow dv (by omega : 2*i<p) ha
  have promote {p i a : ℕ} (pr : p.Prime) (hi : i<18) (big : 34<p) (dv : p∣n-i)
      (ha : 1≤a) (carry : p^a≤2*((n-i)%p^a)) : ¬NoCarry p n := by
    have az : a≠1 := by
      rintro rfl
      simp [Nat.mod_eq_zero_of_dvd dv,pr.ne_zero] at carry
    have := (shift hi big dv a (by omega)).mpr carry
    exact fun no => (not_lt_of_ge this) (no a (by omega))
  constructor
  · intro member p pp big _ forbidden'
    obtain ⟨low,no⟩ := (truncate pp hN).mp forbidden'
    let i := n%p
    have hdiv : p∣n-i := by
      have de := Nat.mod_add_div n p
      have eq : n-i=p*(n/p) := by dsimp [i]; omega
      exact ⟨_,eq⟩
    have pm := Nat.mem_primeFactors.mpr ⟨pp,hdiv,show n-i≠0 by change n-(n%p)≠0; omega⟩
    obtain ⟨top',deep⟩ := mem_filter.mp member
    obtain ⟨_,_,shallow⟩ := mem_filter.mp top'
    by_cases small : 2*(n-i)<p^3
    · obtain ⟨a,ha,_,hh⟩ := (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.single_digit_iff pp (by dsimp [i]; omega) hdiv small).mpr
        (shallow i low p pm big small)
      exact promote pp low big hdiv ha hh no
    · obtain ⟨a,ha,hh⟩ := (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.cofactor_digit_iff pp hdiv).mpr (deep i low p pm big (by omega))
      exact promote pp low big hdiv ha hh no
  · intro all
    have witness {p i : ℕ} (hi : i<18) (mem : p∈(n-i).primeFactors) (big : 34<p) :
        ∃ a, 1≤a ∧ a≤Nat.log p (2*(n-i)) ∧ p^a≤2*((n-i)%p^a) := by
      obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp mem
      have pi := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv
      have rem : n%p=i := by
        rw [←Nat.sub_add_cancel (by omega : i≤n),Nat.add_mod, Nat.mod_eq_zero_of_dvd dv,zero_add,
          Nat.mod_mod,Nat.mod_eq_of_lt (by omega : i<p)]
      have no := all p pr big (by omega)
      have no' : ¬(n%p<18 ∧ NoCarry p n) := fun pair => no ((truncate pr hN).mpr pair)
      rw [not_and] at no'
      have fail := no' (by omega)
      unfold NoCarry at fail
      push Not at fail
      obtain ⟨a,ha,hh⟩ := fail
      have carry := (shift hi big dv a (by omega)).mp hh
      have le := carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le ..))
      exact ⟨a,by omega,(Nat.le_log_iff_pow_le pr.one_lt (by omega)).mpr le,carry⟩
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_range.mpr hN,hn,?_⟩
      intro i hi p pm big small
      obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp pm
      exact (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.single_digit_iff pr (Nat.pos_of_ne_zero nz) dv small).mp (witness hi pm big)
    · intro i hi p pm big _
      obtain ⟨a,ha,_,carry⟩ := witness hi pm big
      exact (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.cofactor_digit_iff (Nat.prime_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors pm)).mp
        ⟨a,ha,carry⟩

/-- At the stated depth the total cost of ignoring the small primes is at most N / (2B) for positive B. -/
theorem deep_loss :
  let top (N : ℕ) := (range N).filter fun n => 18≤n ∧ ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → 2*(n-i)<p^3 → p≤2*((n-i)/p%p)
  let survivors (N : ℕ) := (top N).filter fun n => ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → p^3≤2*(n-i) →
      ∃ v∈p.digits ((n-i)/p), p≤2*v
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let short (N h : ℕ) := (Ico 18 N).filter fun n => ∀ p∈bases N h, ¬forbidden N p n
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  ∀ (N B : ℕ) (hN : 2≤N),
    2*B*((short N (depth B)) \ survivors N).card≤N := by
  intro top survivors forbidden bases short depth N B hN
  let NoCarry (p n : ℕ) : Prop := ∀ a : ℕ, 2≤a → 2*(n%p^a)<p^a
  let T (i : ℕ) := (range N).filter fun n => ∃ p : ℕ, p.Prime ∧ 17<p ∧ p^(depth B)≤N ∧
      p.Coprime 1 ∧ (1*n+0)%p=i ∧ ∀ a : ℕ, 2≤a → (1*n+0)%p^a+(1*n+0)%p^a<p^a
  apply le_trans (Nat.mul_le_mul_left _ (card_le_card (show short N (depth B) \ survivors N ⊆ (range 18).biUnion T from ?_)))
  · exact eighteen_offsets N B 1 0 hN
  intro n hn
  obtain ⟨hs,fail⟩ := mem_sdiff.mp hn
  obtain ⟨win,pass⟩ := mem_filter.mp hs
  obtain ⟨lo,hi⟩ := mem_Ico.mp win
  rw [all_sites lo hi] at fail
  push Not at fail
  obtain ⟨p,pr,big,cap,bad⟩ := fail
  obtain ⟨unit,no⟩ := (truncate pr hi).mp bad
  have small : p^(depth B)≤N := by
    by_contra! large
    exact pass p (mem_filter.mpr ⟨mem_range.mpr (by omega),pr,big,large⟩) bad
  exact mem_biUnion.mpr ⟨n%p,mem_range.mpr unit,mem_filter.mpr ⟨mem_range.mpr hi,p,pr,by omega,small,
    by simp,by simp,by simpa [NoCarry,two_mul] using no⟩⟩

/-- The product of h retained primes dividing the same shifted integer would exceed N. -/
theorem event_degree :
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  ∀ {N h n : ℕ} (lo : 18≤n) (hi : n<N) (hh : 1≤h),
    ((bases N h).filter (fun p => forbidden N p n)).card≤18*(h-1) := by
  intro forbidden bases N h n lo hi hh
  let Q (i : ℕ) := (bases N h).filter (fun p => p∣n-i)
  have single (i : ℕ) (small : i<18) : (Q i).card≤h-1 := by
    have nz : 0<n-i := by omega
    rcases (Q i).eq_empty_or_nonempty with e | ne
    · simp [e]
    let b := (Q i).min' ne
    have bm := (Q i).min'_mem ne
    obtain ⟨bp,_,large⟩ := (mem_filter.mp (mem_filter.mp bm).1).2
    have subs : Q i⊆(n-i).primeFactors := by
      intro p hp
      obtain ⟨base,dvd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp base).2.1,dvd,nz.ne'⟩
    have pd := (Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => t) subs).trans (Nat.prod_primeFactors_dvd (n-i))
    have lb : b^(Q i).card≤∏ p∈Q i,p := by
      simpa only [prod_const,id_eq] using (prod_le_prod (s:=Q i) (f:=fun _ => b) (g:=id)
        (fun p hp => Nat.zero_le _) (fun p hp => (Q i).min'_le _ hp))
    by_contra! contrary
    have step := Nat.pow_le_pow_right bp.pos (show h≤(Q i).card by omega)
    have := (step.trans lb).trans (Nat.le_of_dvd nz pd)
    omega
  have inc : (bases N h).filter (fun p => forbidden N p n) ⊆ (range 18).biUnion Q := by
    intro p hp
    obtain ⟨base,bad⟩ := mem_filter.mp hp
    have eq := Nat.mod_add_div n p
    have dvd : p∣n-(n%p) := ⟨n/p,by omega⟩
    exact mem_biUnion.mpr ⟨n%p,mem_range.mpr bad.1,mem_filter.mpr ⟨base,dvd⟩⟩
  calc
    _ ≤ _ := card_le_card inc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _i∈range 18,(h-1) := sum_le_sum fun i hi => single i (mem_range.mp hi)
    _ = _ := by simp

/-- Inclusion-exclusion stops at L when each point belongs to at most L of the forbidden sets. -/
theorem bounded_sieve {α β : Type*} [DecidableEq α] [DecidableEq β] (W : Finset α) (P : Finset β)
    (hit : β → α → Prop) [DecidableRel hit] (L : ℕ)
    (cap : ∀ n∈W,(P.filter (fun p => hit p n)).card≤L) :
    (((W.filter (fun n => ∀ p∈P, ¬hit p n)).card : ℕ) : ℤ) =
    ∑ s∈P.powerset.filter (fun s => s.card≤L),
      (-1:ℤ)^s.card * ((W.filter (fun n => ∀ p∈s,hit p n)).card : ℤ) := by
  classical
  let F := P.powerset.filter (fun s => s.card≤L)
  have single (n) (hn : n∈W) :
      (if ∀ p∈P, ¬hit p n then (1:ℤ) else 0) =
      ∑ s∈F, (if ∀ p∈s,hit p n then (-1:ℤ)^s.card else 0) := by
    let E := P.filter (fun p => hit p n)
    have eq : F.filter (fun s => ∀ p∈s,hit p n) = E.powerset := by
      ext s
      constructor
      · intro hs
        obtain ⟨f,a⟩ := mem_filter.mp hs
        have sub := mem_powerset.mp (mem_filter.mp f).1
        exact mem_powerset.mpr fun p hp => mem_filter.mpr ⟨sub hp,a p hp⟩
      · intro hs
        have sub := mem_powerset.mp hs
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (filter_subset ..)),
          (card_le_card sub).trans (cap n hn)⟩,fun p hp => (mem_filter.mp (sub hp)).2⟩
    have empty : E=∅ ↔ ∀ p∈P, ¬hit p n := by simp [E,filter_eq_empty_iff]
    rw [←sum_filter,eq,Finset.sum_powerset_neg_one_pow_card]
    simp only [empty]
  calc
    _ = ∑ n∈W, (if ∀ p∈P, ¬hit p n then (1:ℤ) else 0) := by simp [←sum_filter]
    _ = ∑ n∈W, ∑ s∈F, (if ∀ p∈s,hit p n then (-1:ℤ)^s.card else 0) := sum_congr rfl single
    _ = ∑ s∈F, ∑ n∈W, (if ∀ p∈s,hit p n then (-1:ℤ)^s.card else 0) := sum_comm
    _ = _ := sum_congr rfl (fun s _ => by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm])

theorem periodic :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  ∀ {N p M : ℕ} (pr : p.Prime) (cap : p≤2*N) (div : modulus N p∣M) (n : ℕ),
    forbidden N p (n%M) ↔ forbidden N p n := by
  intro modulus forbidden N p M pr cap div n
  have le : 1≤Nat.log p (2*N) := Nat.le_log_of_pow_le pr.one_lt (by simpa using cap)
  have pd : p∣M := (dvd_pow_self p (by omega : Nat.log p (2*N)≠0)).trans div
  unfold forbidden
  rw [Nat.mod_mod_of_dvd _ pd]
  refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun ha => ?_
  rw [Nat.mod_mod_of_dvd _ ((pow_dvd_pow p (mem_Icc.mp ha).2).trans div)]

theorem count_below :
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  ∀ {X M r : ℕ} (hr : r<M),
    ((range X).filter (fun n => n%M=r)).card=countBelow X M r := by
  intro countBelow X M r hr
  have pos : 0<M := by omega
  have bound (q : ℕ) : q<countBelow X M r ↔ M*q+r<X := by
    change q+1 ≤ (X+(M-1-r))/M ↔ _
    rw [Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm q M]
    omega
  have eq : (range X).filter (fun n => n%M=r) =
      (range (countBelow X M r)).image (fun q => M*q+r) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hm,rem⟩ := mem_filter.mp hn
      have row := Nat.div_add_mod n M
      rw [rem] at row
      exact mem_image.mpr ⟨n/M,mem_range.mpr ((bound _).mpr (row.trans_lt (mem_range.mp hm))),row⟩
    · intro hn
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr ((bound _).mp (mem_range.mp hq)),by simp [Nat.mul_add_mod,Nat.mod_eq_of_lt hr]⟩
  rw [eq,card_image_of_injective _ (fun q t eq => Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel eq)),card_range]

theorem count_interval :
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  ∀ {N M r : ℕ} (lo : 18≤N) (hr : r<M),
    ((Ico 18 N).filter (fun n => n%M=r)).card=countBelow N M r-countBelow 18 M r := by
  intro countBelow N M r lo hr
  have eq : (Ico 18 N).filter (fun n => n%M=r) =
      (range N).filter (fun n => n%M=r) \ (range 18).filter (fun n => n%M=r) := by
    ext n; by_cases e : n%M=r <;> simp [e] <;> omega
  have inc : (range 18).filter (fun n => n%M=r) ⊆ (range N).filter (fun n => n%M=r) :=
    filter_subset_filter _ (range_mono lo)
  rw [eq,card_sdiff_of_subset inc,count_below hr,count_below hr]

theorem intersection_exact :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  let intersectionTerm (N : ℕ) (s : Finset ℕ) : ℕ :=
    let M := ∏ p∈s,modulus N p
    let R := (range M).filter fun r => ∀ p∈s, forbidden N p r
    ∑ r∈R, (countBelow N M r-countBelow 18 M r)
  ∀ {N h : ℕ} (lo : 18≤N) {s : Finset ℕ} (hs : s⊆bases N h),
    ((Ico 18 N).filter (fun n => ∀ p∈s,forbidden N p n)).card=intersectionTerm N s := by
  intro modulus forbidden bases countBelow intersectionTerm N h lo s hs
  let M := ∏ p∈s,modulus N p
  have pos : 0<M := Finset.prod_pos fun p hp => pow_pos ((mem_filter.mp (hs hp)).2.1.pos) _
  let R := (range M).filter (fun r => ∀ p∈s,forbidden N p r)
  have per (n) : (∀ p∈s,forbidden N p (n%M)) ↔ ∀ p∈s,forbidden N p n := by
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    obtain ⟨cap,pr,_,_⟩ := mem_filter.mp (hs hp)
    have c := mem_range.mp cap
    exact periodic pr (by omega) (dvd_prod_of_mem (modulus N) hp) n
  have eq : (Ico 18 N).filter (fun n => ∀ p∈s,forbidden N p n) =
      (Ico 18 N).filter (fun n => n%M∈R) := by
    ext n
    simp only [mem_filter]
    exact and_congr_right fun _ => (per n).symm.trans (by simp [R,Nat.mod_lt _ pos])
  change _=∑ r∈R,(countBelow N M r-countBelow 18 M r)
  rw [eq,←sum_card_fiberwise_eq_card_filter (Ico 18 N) R (fun n => n%M)]
  exact sum_congr rfl fun r hr => count_interval lo (mem_range.mp (mem_filter.mp hr).1)

theorem sieve_exact :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let short (N h : ℕ) := (Ico 18 N).filter fun n => ∀ p∈bases N h, ¬forbidden N p n
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  let intersectionTerm (N : ℕ) (s : Finset ℕ) : ℕ :=
    let M := ∏ p∈s,modulus N p
    let R := (range M).filter fun r => ∀ p∈s, forbidden N p r
    ∑ r∈R, (countBelow N M r-countBelow 18 M r)
  let sieveSum (N h : ℕ) : ℤ :=
    ∑ s∈(bases N h).powerset.filter (fun s => s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (intersectionTerm N s : ℤ)
  ∀ (N h : ℕ) (lo : 18≤N) (hh : 1≤h),
    ((short N h).card : ℤ)=sieveSum N h := by
  intro modulus forbidden bases short countBelow intersectionTerm sieveSum N h lo hh
  have eq := bounded_sieve (Ico 18 N) (bases N h) (forbidden N) (18*(h-1))
    (fun n hn => event_degree (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 hh)
  refine eq.trans (sum_congr rfl (fun s hs => ?_))
  rw [intersection_exact lo (mem_powerset.mp (mem_filter.mp hs).1)]

theorem residue_count :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  ∀ {N p j : ℕ} (pr : p.Prime) (big : 34<p) (hj : Nat.log p (2*N)=j+1),
    (residues N p).card≤18*p^j := by
  intro modulus forbidden residues N p j pr big hj
  have sub : residues N p ⊆ (range 18).biUnion (fun i =>
      (range (p^(j+1))).filter (fun r => r%p=i)) := by
    intro r hr
    have mem : r∈range (modulus N p) ∧ forbidden N p r := by simpa only [residues,mem_filter] using hr
    obtain ⟨cap,bad⟩ := mem
    exact mem_biUnion.mpr ⟨r%p,mem_range.mpr bad.1,mem_filter.mpr ⟨by simpa only [modulus,hj] using cap,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _i∈range 18,p^j := by
      apply sum_le_sum
      intro i hi
      have ip : i<p := by have := mem_range.mp hi; omega
      rw [count_below ip]
      change (p^(j+1)+(p-1-i))/p≤p^j
      rw [pow_succ',Nat.mul_add_div pr.pos,Nat.div_eq_of_lt (by omega : p-1-i<p)]
      simp
    _ = _ := by simp

/-- At a fixed depth, prime sparsity bounds the combined number of residues from incomplete singleton periods by o(N). -/
theorem few_singletons :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  ∀ (h C : ℕ),
    ∃ B : ℕ, ∀ N≥B,
    C*(∑ p∈bases N h,(residues N p).card)≤N := by
  intro modulus forbidden bases residues h C
  obtain ⟨Z₀,cut⟩ := prime_sparsity (2*18*C*(h+1))
  refine ⟨max 18 ((max 1 Z₀)^(h+1)),?_⟩
  intro N hh
  have npos : 0<N := by omega
  let P (j : ℕ) := (bases N h).filter (fun p => Nat.log p (2*N)=j+1)
  have shell (j : ℕ) (jh : j<h+1) :
      (2*18*C*(h+1))*((P j).card*(Nat.nthRoot (j+1) (2*N))^j)≤2*N := by
    let z := Nat.nthRoot (j+1) (2*N)
    have co : max 1 Z₀≤z := (Nat.le_nthRoot_iff (by omega)).mpr ((Nat.pow_le_pow_right
      (by omega : 0 < max 1 Z₀) (by omega : j+1≤h+1)).trans (by omega))
    have sub : P j ⊆ Nat.primesLE z := by
      intro p hp
      obtain ⟨pb,pj⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_nthRoot_iff (by omega)).mpr
        (by simpa only [←pj] using Nat.pow_log_le_self p (by omega : 2*N≠0)),(mem_filter.mp pb).2.1⟩
    have cnt := card_le_card sub
    rw [Nat.primesLE_card_eq_primeCounting] at cnt
    have save := cut z (by omega)
    have pf : z^(j+1)≤2*N := Nat.pow_nthRoot_le (Or.inl (by omega))
    change _*((P j).card*z^j)≤2*N
    rw [←Nat.mul_assoc]
    calc
      _ ≤ z*z^j := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ cnt).trans save)
      _ ≤ _ := by simpa [pow_succ',z] using pf
  have each (j : ℕ) (jh : j<h+1) :
      (2*C*(h+1))*(∑ p∈P j,(residues N p).card)≤2*N := by
    let z := Nat.nthRoot (j+1) (2*N)
    have cnt : (∑ p∈P j,(residues N p).card)≤(P j).card*(18*z^j) := by
      apply le_trans (sum_le_sum (g:=fun _ => 18*z^j) (fun p hp => ?_)) (by simp)
      obtain ⟨pb,pj⟩ := mem_filter.mp hp
      obtain ⟨_,pr,big,_⟩ := mem_filter.mp pb
      have pz : p≤z := (Nat.le_nthRoot_iff (by omega)).mpr (by simpa only [←pj] using Nat.pow_log_le_self p (by omega : 2*N≠0))
      exact (residue_count pr big pj).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pz _))
    calc
      _ ≤ (2*C*(h+1))*((P j).card*(18*z^j)) := Nat.mul_le_mul_left _ cnt
      _ = (2*18*C*(h+1))*((P j).card*z^j) := by ring
      _ ≤ _ := shell j jh
  have split : (∑ j∈range (h+1), ∑ p∈P j,(residues N p).card) =
      ∑ p∈bases N h,(residues N p).card := by
    have pos {p : ℕ} (hp : p∈bases N h) : 1≤Nat.log p (2*N) := by
      obtain ⟨cap,pr,_,_⟩ := mem_filter.mp hp
      have z := mem_range.mp cap
      exact Nat.le_log_of_pow_le pr.one_lt (by simpa using (show p≤2*N by omega))
    have maps (p : ℕ) (hp : p∈bases N h) : Nat.log p (2*N)-1∈range (h+1) := by
      obtain ⟨_,pr,big,pow⟩ := mem_filter.mp hp
      have u : 2*N<p^(h+1) := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (p^h) (show 2≤p by omega)]
      have := (Nat.log_lt_iff_lt_pow pr.one_lt (by omega)).mpr u
      exact mem_range.mpr (by omega)
    rw [←sum_fiberwise_of_maps_to maps (fun p => (residues N p).card)]
    apply sum_congr rfl; intro j _
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [P,mem_filter]
    exact and_congr_right fun hp => by have := pos hp; omega
  have total := sum_le_sum (s:=range (h+1)) (f:=fun j => (2*C*(h+1))*(∑ p∈P j,(residues N p).card))
    (g:=fun _ => 2*N) (fun j hj => each j (mem_range.mp hj))
  rw [←Finset.mul_sum,split,sum_const,card_range,nsmul_eq_mul] at total
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*(h+1) by omega)
  nlinarith only [total]

theorem singleton_error :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  let intersectionTerm (N : ℕ) (s : Finset ℕ) : ℕ :=
    let M := ∏ p∈s,modulus N p
    let R := (range M).filter fun r => ∀ p∈s, forbidden N p r
    ∑ r∈R, (countBelow N M r-countBelow 18 M r)
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  let whole (N p : ℕ) := (N/modulus N p)*(residues N p).card
  ∀ {N h p : ℕ} (lo : 18≤N) (hp : p∈bases N h),
    intersectionTerm N {p} ≤ whole N p+(residues N p).card ∧
    whole N p ≤ intersectionTerm N {p}+(residues N p).card := by
  intro modulus forbidden bases countBelow intersectionTerm residues whole N h p lo hp
  let M := modulus N p
  obtain ⟨cap,pr,big,_⟩ := mem_filter.mp hp
  have le : 1≤Nat.log p (2*N) := Nat.le_log_of_pow_le pr.one_lt (by have := mem_range.mp cap; simpa using (show p≤2*N by omega))
  have mlarge : 18<M := by have := Nat.le_self_pow (show Nat.log p (2*N)≠0 by omega) p; dsimp [M,modulus]; omega
  have eq : intersectionTerm N {p} = ∑ r∈residues N p, (countBelow N M r-countBelow 18 M r) := by
    simp only [intersectionTerm,residues,M,prod_singleton,mem_singleton,forall_eq]
    apply sum_congr _ (fun _ _ => rfl)
    ext r; simp
  rw [eq]
  have one (r) (hr : r∈residues N p) :
      countBelow N M r-countBelow 18 M r ≤ N/M+1 ∧ N/M≤(countBelow N M r-countBelow 18 M r)+1 := by
    have mem : r∈range M ∧ forbidden N p r := by simpa only [residues,M,mem_filter] using hr
    have rlt : r<M := mem_range.mp mem.1
    have pos : 0<M := by omega
    have lower : N/M≤countBelow N M r := Nat.div_le_div_right (by change N≤N+(M-1-r); omega)
    have upper : countBelow N M r≤N/M+1 := by
      calc
        _ ≤ (N+M)/M := Nat.div_le_div_right (by change N+(M-1-r)≤N+M; omega)
        _ = _ := Nat.add_div_right _ pos
    have cutoff : countBelow 18 M r≤1 := by
      change (18+(M-1-r))/M≤1
      have u : (18+(M-1-r))/M<2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
      omega
    omega
  constructor
  · calc
      _ ≤ ∑ _r∈residues N p,(N/M+1) := sum_le_sum fun r hr => (one r hr).1
      _ = _ := by simp [whole,M]; ring
  · calc
      _ = ∑ _r∈residues N p,N/M := by simp [whole,M,Nat.mul_comm]
      _ ≤ ∑ r∈residues N p,((countBelow N M r-countBelow 18 M r)+1) := sum_le_sum fun r hr => (one r hr).2
      _ = _ := by simp [sum_add_distrib]

theorem strata {α : Type*} [DecidableEq α] (P : Finset α) (L : ℕ) (hl : 1≤L) (f : Finset α→ℤ) :
    (∑ s∈P.powerset.filter (fun s => s.card≤L), f s) =
    f ∅ + (∑ p∈P,f {p}) + ∑ s∈P.powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤L),f s := by
  classical
  let F := P.powerset.filter (fun s => s.card≤L)
  have one : F.filter (fun s => ¬2 ≤ s.card) = insert ∅ (P.image (fun p => ({p}:Finset α))) := by
    ext s
    constructor
    · intro hs
      obtain ⟨mem,small⟩ := mem_filter.mp hs
      by_cases e : s=∅
      · simp [e]
      · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
        obtain ⟨p,rfl⟩ := card_eq_one.mp (show s.card=1 by omega)
        have sub := mem_powerset.mp (mem_filter.mp mem).1
        exact mem_insert_of_mem (mem_image.mpr ⟨p,sub (mem_singleton_self _),rfl⟩)
    · intro hs
      rcases mem_insert.mp hs with rfl|hs
      · simp [F]
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
        simp [F,hp,hl]
  have many : F.filter (fun s => 2 ≤ s.card) = P.powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤L) := by
    ext s; simp [F,and_assoc,and_left_comm,and_comm]
  change (∑ s∈F,f s)=_
  rw [←sum_filter_add_sum_filter_not (s:=F) (fun s => 2 ≤ s.card),many,one,sum_insert (by simp),
    sum_image (fun _ _ _ _ eq => Finset.singleton_injective eq)]
  ring

theorem estimate_error :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let short (N h : ℕ) := (Ico 18 N).filter fun n => ∀ p∈bases N h, ¬forbidden N p n
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  let intersectionTerm (N : ℕ) (s : Finset ℕ) : ℕ :=
    let M := ∏ p∈s,modulus N p
    let R := (range M).filter fun r => ∀ p∈s, forbidden N p r
    ∑ r∈R, (countBelow N M r-countBelow 18 M r)
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  let whole (N p : ℕ) := (N/modulus N p)*(residues N p).card
  let higher (N h : ℕ) : ℤ :=
    ∑ s∈(bases N h).powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (intersectionTerm N s : ℤ)
  let estimate (N h : ℕ) : ℤ :=
    ((N-18:ℕ):ℤ) - (∑ p∈bases N h, (whole N p : ℤ)) + higher N h
  ∀ {N h : ℕ} (lo : 18≤N) (hh : 2≤h),
    |estimate N h-((short N h).card:ℤ)| ≤ (∑ p∈bases N h,(residues N p).card : ℕ) := by
  intro modulus forbidden bases short countBelow intersectionTerm residues whole higher estimate N h lo hh
  let sieveSum (N h : ℕ) : ℤ :=
    ∑ s∈(bases N h).powerset.filter (fun s => s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (intersectionTerm N s : ℤ)
  have split := strata (bases N h) (18*(h-1)) (by omega)
    (fun s => (-1:ℤ)^s.card*(intersectionTerm N s:ℤ))
  have zero : intersectionTerm N ∅=N-18 := by
    have e := intersection_exact (h:=h) lo (empty_subset (bases N h))
    change ((Ico 18 N).filter (fun n => ∀ p∈(∅:Finset ℕ),forbidden N p n)).card=intersectionTerm N ∅ at e
    simpa only [notMem_empty,false_implies,implies_true,filter_true_of_mem, Nat.card_Ico] using e.symm
  have eq : ((short N h).card:ℤ) = ((N-18:ℕ):ℤ) - (∑ p∈bases N h,(intersectionTerm N {p}:ℤ)) + higher N h := by
    rw [sieve_exact N h lo (by omega)]
    simpa only [sieveSum,higher,card_empty,pow_zero,one_mul,zero,card_singleton,pow_one,neg_one_mul,
      sum_neg_distrib,sub_eq_add_neg] using split
  rw [eq]
  have diff : estimate N h-(((N-18:ℕ):ℤ)-(∑ p∈bases N h,(intersectionTerm N {p}:ℤ))+higher N h) =
      ∑ p∈bases N h, ((intersectionTerm N {p}:ℤ)-(whole N p:ℤ)) := by
    rw [sum_sub_distrib]; unfold estimate; ring
  rw [diff,Nat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro p hp
  have both := singleton_error lo hp
  change intersectionTerm N {p}≤whole N p+(residues N p).card ∧ whole N p ≤ intersectionTerm N {p}+(residues N p).card at both
  obtain ⟨le,ge⟩ := both
  exact abs_le.mpr ⟨by exact_mod_cast (show (-(↑(residues N p).card:ℤ))≤(intersectionTerm N {p}:ℤ)-whole N p by omega),
    by omega⟩

/-- Each complete prime-power block has eighteen low units digits and exactly (p+1)/2 choices per further digit. -/
theorem radix_count (p : ℕ) (big : 34<p) (t : ℕ) :
    ((range (p^(t+1))).filter (fun r => r%p<18 ∧
      ∀ a∈Icc 2 (t+1),2*(r%p^a)<p^a)).card=18*((p+1)/2)^t := by
  let A (j : ℕ) := (range (p^j)).filter (fun r => r%p<18 ∧ ∀ a∈Icc 2 j,2*(r%p^a)<p^a)
  have memA (j r : ℕ) : r∈A j ↔ r<p^j ∧ r%p<18 ∧ ∀ a∈Icc 2 j,2*(r%p^a)<p^a := by simp only [A,mem_filter,mem_range]
  change (A (t+1)).card=_
  induction t with
  | zero =>
    have eq : A 1=range 18 := by
      ext r
      simp only [A,pow_one,mem_filter,mem_range]
      constructor
      · rintro ⟨cap,low,_⟩; rwa [Nat.mod_eq_of_lt cap] at low
      · intro low
        exact ⟨by omega,by rwa [Nat.mod_eq_of_lt (by omega : r<p)],fun a ha => by have := mem_Icc.mp ha; omega⟩
    simp [eq]
  | succ t ih =>
    let M := p^(t+1)
    let b := (p+1)/2
    have pos : 0<M := pow_pos (by omega : 0<p) _
    have pd : p∣M := dvd_pow_self p (by omega : t+1≠0)
    have old (r) (hr : r∈A (t+1)) : 2*r<M := by
      obtain ⟨cap,low,all⟩ := (memA _ _).mp hr
      have small : r<M := cap
      by_cases k : t=0
      · subst t; simp [M] at small ⊢; rw [Nat.mod_eq_of_lt small] at low; omega
      · have z := all (t+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
        change 2*(r%M)<M at z
        rwa [Nat.mod_eq_of_lt small] at z
    have bij : (A (t+1+1)).card=(A (t+1) ×ˢ range b).card := by
      refine card_bij' (fun n _ => (n%M,n/M)) (fun z _ => M*z.2+z.1) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨cap,unit,all⟩ := (memA _ _).mp hn
        have lt := cap
        have high := all (t+1+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
        rw [Nat.mod_eq_of_lt lt, pow_succ] at high
        change 2*n<M*p at high
        refine mem_product.mpr ⟨(memA _ _).mpr ⟨Nat.mod_lt _ pos,?_,?_⟩, mem_range.mpr ?_⟩
        · rwa [Nat.mod_mod_of_dvd _ pd]
        · intro a ha
          obtain ⟨l,u⟩ := mem_Icc.mp ha
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p u)]
          exact all a (mem_Icc.mpr ⟨l,by omega⟩)
        · by_contra! bad
          have ord : p≤2*(n/M) := by dsimp [b] at bad; omega
          have d := Nat.div_mul_le_self n M
          nlinarith only [Nat.mul_le_mul_left M ord,d,high]
      · rintro ⟨r,q⟩ hz
        obtain ⟨hr,hq⟩ := mem_product.mp hz
        have small := old r hr
        obtain ⟨cap,unit,all⟩ := (memA _ _).mp hr
        have rlt : r<M := cap
        have qlt : q<b := mem_range.mp hq
        have ord : 2*q+1≤p := by dsimp [b] at qlt; omega
        have high : 2*(M*q+r)<M*p := by nlinarith only [small,Nat.mul_le_mul_left M ord]
        have rem : (M*q+r)%M=r := by simp [Nat.mod_eq_of_lt rlt]
        have eq : p^(t+1+1)=M*p := pow_succ _ _
        apply (memA _ _).mpr
        refine ⟨by change M*q+r<p^(t+1+1); rw [eq]; omega,?_,?_⟩
        · rw [←Nat.mod_mod_of_dvd (M*q+r) pd,rem]; exact unit
        · intro a ha
          obtain ⟨al,ah⟩ := mem_Icc.mp ha
          by_cases last : a=t+1+1
          · subst a; rw [eq,Nat.mod_eq_of_lt (by omega : M*q+r<M*p)]; exact high
          · have prior : a≤t+1 := by omega
            rw [←Nat.mod_mod_of_dvd (M*q+r) (pow_dvd_pow p prior),rem]
            exact all a (mem_Icc.mpr ⟨al,prior⟩)
      · intro n _; exact Nat.div_add_mod n M
      · rintro ⟨r,q⟩ hz
        have cap : r<M := ((memA _ _).mp (mem_product.mp hz).1).1
        apply Prod.ext
        · change (M*q+r)%M=r; simp [Nat.mod_eq_of_lt cap]
        · change (M*q+r)/M=q; rw [Nat.mul_add_div pos,Nat.div_eq_of_lt cap,Nat.add_zero]
    rw [bij,card_product,card_range,ih,pow_succ]; ring

theorem residues_exact :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  ∀ {N p : ℕ} (pr : p.Prime) (big : 34<p) (cap : p≤2*N),
    (residues N p).card=18*((p+1)/2)^(Nat.log p (2*N)-1) := by
  intro modulus forbidden residues N p pr big cap
  have jpos : 1≤Nat.log p (2*N) := Nat.le_log_of_pow_le pr.one_lt (by simpa using cap)
  have eq : Nat.log p (2*N)=Nat.log p (2*N)-1+1 := by omega
  let t := Nat.log p (2*N)-1
  have seteq : residues N p=(range (p^(t+1))).filter (fun r => r%p<18 ∧ ∀ a∈Icc 2 (t+1),2*(r%p^a)<p^a) := by
    ext r
    simp only [residues,forbidden,modulus,mem_filter,mem_range]
    change _ ↔ r<p^(t+1) ∧ r%p<18 ∧ ∀ a∈Icc 2 (t+1),2*(r%p^a)<p^a
    rw [show t+1=Nat.log p (2*N) from eq.symm]
  rw [seteq]
  exact radix_count p big t

/-- The Chinese remainder bijection restricts to any collection of local residue sets. -/
theorem crt_card (s : Finset ℕ) (m : ℕ→ℕ) (B : ℕ→Finset ℕ)
    (nz : ∀ p∈s,0 < m p) (cop : Set.Pairwise (s:Set ℕ) (fun p q => Nat.Coprime (m p) (m q)))
    (valid : ∀ p∈s,B p⊆range (m p)) :
    ((range (∏ p∈s,m p)).filter (fun r => ∀ p∈s,r%m p∈B p)).card=∏ p∈s,(B p).card := by
  classical
  let M := ∏ p∈s,m p
  let box := (range M).filter (fun r => ∀ p∈s,r%m p∈B p)
  let coord (r : Fin M) (p : s) : Fin (m p) := ⟨r.val % m p,Nat.mod_lt _ (nz p p.prop)⟩
  have surj : Function.Surjective coord := by
    intro z
    let x (p : ℕ) := if hp : p∈s then (z ⟨p,hp⟩).val else 0
    let t := Nat.chineseRemainderOfFinset x m s (fun p hp => (nz p hp).ne') cop
    refine ⟨⟨t.val,Nat.chineseRemainderOfFinset_lt_prod ..⟩,?_⟩
    funext p
    apply Fin.ext
    have congr := t.prop p p.prop
    change t.val%m p = x p %m p at congr
    simpa [coord,x,p.prop,Nat.mod_eq_of_lt (z p).isLt] using congr
  have counts : Fintype.card (Fin M)=Fintype.card ((p:s)→Fin (m p)) := by
    simp only [Fintype.card_fin,Fintype.card_pi]
    exact (Finset.prod_attach s m).symm
  have inj : Function.Injective coord := (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq counts)).mpr surj
  have inside (r : ℕ) : r∈box ↔ r<M ∧ ∀p∈s,r%m p∈B p := by
    simp only [box,mem_filter,mem_range]
  let project (r : ↥box) (p : s) : ↥(B p) :=
    let t : Fin M := ⟨r.val,((inside r).mp r.prop).1⟩
    ⟨(coord t p).val,((inside r).mp r.prop).2 p p.prop⟩
  have bij : Function.Bijective project := by
    constructor
    · intro a b eq
      let x : Fin M := ⟨a.val,((inside a).mp a.prop).1⟩
      let y : Fin M := ⟨b.val,((inside b).mp b.prop).1⟩
      have same : coord x=coord y := funext (fun p => Fin.ext (congrArg Subtype.val (congrFun eq p)))
      exact Subtype.ext (congrArg Fin.val (inj same))
    · intro z
      have lt (p : s) : (z p).val < m p := mem_range.mp (valid p p.prop (z p).prop)
      let y (p : s) : Fin (m p) := ⟨(z p).val,lt p⟩
      obtain ⟨r,eq⟩ := surj y
      have pass : r.val∈box := (inside _).mpr ⟨r.isLt,fun p hp => by
        have e := congrArg Fin.val (congrFun eq ⟨p,hp⟩)
        change r.val%m p=(z ⟨p,hp⟩).val at e
        rw [e]; exact (z ⟨p,hp⟩).prop⟩
      exact ⟨⟨r,pass⟩,funext fun p => Subtype.ext (congrArg Fin.val (congrFun eq p))⟩
  have res := Fintype.card_of_bijective bij
  simp only [Fintype.card_coe,Fintype.card_pi,←Finset.attach_eq_univ] at res
  exact res.trans (Finset.prod_attach s (fun p => (B p).card))

theorem joint_counts :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  ∀ {N h : ℕ} {s : Finset ℕ} (hs : s⊆bases N h) (keep : Bool),
    ((range (∏ p∈s,modulus N p)).filter (fun r => ∀ p∈s,
      if keep then ¬ forbidden N p r else forbidden N p r)).card =
    ∏ p∈s,(if keep then modulus N p-(residues N p).card else (residues N p).card) := by
  intro modulus forbidden bases residues N h s hs keep
  let m := modulus N
  let B (p : ℕ) := if keep then (range (m p)) \ residues N p else residues N p
  have prime {p} (hp : p∈s) := (mem_filter.mp (hs hp)).2.1
  have nz (p) (hp : p∈s) : 0 < m p := pow_pos (prime hp).pos _
  have cop : Set.Pairwise (s:Set ℕ) (fun p q => Nat.Coprime (m p) (m q)) := by
    intro p hp q hq ne
    exact (((Nat.coprime_primes (prime hp) (prime hq)).mpr ne).pow_left _).pow_right _
  have inside (p) : residues N p⊆range (m p) := fun r hr => by
    simp only [residues,mem_filter] at hr; exact hr.1
  have subset (p) (_ : p∈s) : B p⊆range (m p) := by cases keep <;> simp [B,sdiff_subset,inside]
  have count := crt_card s m B nz cop subset
  refine Eq.trans ?_ (count.trans (prod_congr rfl fun p _ => ?_))
  · apply congrArg Finset.card
    ext r
    simp only [mem_filter]
    refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
    have cap := mem_range.mp (mem_filter.mp (hs hp)).1
    have rem := periodic (prime hp) (show p≤2*N by omega) (dvd_refl (m p)) r
    change forbidden N p (r%m p) ↔ forbidden N p r at rem
    have e : r%m p∈residues N p ↔ forbidden N p r := by
      simp only [residues,mem_filter,mem_range]
      change (r%m p < m p ∧ _) ↔ _
      rw [and_iff_right (Nat.mod_lt _ (nz p hp))]; exact rem
    cases keep <;> simp [B,e,Nat.mod_lt _ (nz p hp)]
  · cases keep <;> simp [B,m,card_sdiff_of_subset (inside p)]

/-- The product of any two different local moduli exceeds twice the observation horizon. -/
theorem long_period :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  ∀ {N h : ℕ} {s : Finset ℕ} (hs : s⊆bases N h) (two : 2 ≤ s.card),
    2*N < ∏ p∈s,modulus N p := by
  intro modulus bases N h s hs two
  have ge {p : ℕ} (hp : p∈s) : 2*N<(modulus N p)^2 := by
    obtain ⟨cap,pr,big,_⟩ := mem_filter.mp (hs hp)
    have c := mem_range.mp cap
    have j : 1≤Nat.log p (2*N) := Nat.le_log_of_pow_le pr.one_lt (by simpa using (show p≤2*N by omega))
    have hi := Nat.lt_pow_succ_log_self pr.one_lt (2*N)
    change 2*N<(p^Nat.log p (2*N))^2
    rw [←pow_mul]
    exact hi.trans_le (Nat.pow_le_pow_right pr.pos (by omega))
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (by omega : 1<s.card)
  have lp := ge hp
  have lq := ge hq
  have mixed : 2*N < modulus N p*modulus N q := by
    rcases le_total (modulus N p) (modulus N q) with le|le
    · exact lp.trans_le (by simpa [pow_two] using Nat.mul_le_mul_left (modulus N p) le)
    · exact lq.trans_le (by simpa [pow_two] using Nat.mul_le_mul_right (modulus N q) le)
  apply mixed.trans_le
  have sub : ({p,q}:Finset ℕ)⊆s := insert_subset hp (singleton_subset_iff.mpr hq)
  have dvd := Finset.prod_dvd_prod_of_subset ({p,q}:Finset ℕ) s (modulus N) sub
  have pos : 0<∏ b∈s,modulus N b := Finset.prod_pos fun b hb => pow_pos ((mem_filter.mp (hs hb)).2.1.pos) _
  simpa [ne] using Nat.le_of_dvd pos dvd

theorem high_exact :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  let intersectionTerm (N : ℕ) (s : Finset ℕ) : ℕ :=
    let M := ∏ p∈s,modulus N p
    let R := (range M).filter fun r => ∀ p∈s, forbidden N p r
    ∑ r∈R, (countBelow N M r-countBelow 18 M r)
  let jointBox (N : ℕ) (s : Finset ℕ) := (range (∏ p∈s,modulus N p)).filter
    (fun r => ∀ p∈s,forbidden N p r)
  ∀ {N h : ℕ} (lo : 18≤N) {s : Finset ℕ} (hs : s⊆bases N h) (two : 2 ≤ s.card),
    intersectionTerm N s=((jointBox N s).filter (fun r => 18≤r ∧ r<N)).card := by
  intro modulus forbidden bases countBelow intersectionTerm jointBox N h lo s hs two
  have exactCount := intersection_exact lo hs
  change ((Ico 18 N).filter (fun n => ∀ p∈s,forbidden N p n)).card=intersectionTerm N s at exactCount
  rw [←exactCount]
  apply congrArg Finset.card
  ext r
  simp only [jointBox,mem_filter,mem_Ico,mem_range]
  have large := long_period hs two
  change 2*N < ∏ p∈s,modulus N p at large
  constructor
  · rintro ⟨⟨lower,upper⟩,hit⟩; exact ⟨⟨by omega,hit⟩,lower,upper⟩
  · exact fun t => ⟨t.2,t.1.2⟩

/-- The singleton terms have a closed formula. Higher intersections count residues in the observation window. -/
theorem arithmetic_eq :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  let intersectionTerm (N : ℕ) (s : Finset ℕ) : ℕ :=
    let M := ∏ p∈s,modulus N p
    let R := (range M).filter fun r => ∀ p∈s, forbidden N p r
    ∑ r∈R, (countBelow N M r-countBelow 18 M r)
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  let whole (N p : ℕ) := (N/modulus N p)*(residues N p).card
  let higher (N h : ℕ) : ℤ :=
    ∑ s∈(bases N h).powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (intersectionTerm N s : ℤ)
  let estimate (N h : ℕ) : ℤ :=
    ((N-18:ℕ):ℤ) - (∑ p∈bases N h, (whole N p : ℤ)) + higher N h
  let jointBox (N : ℕ) (s : Finset ℕ) := (range (∏ p∈s,modulus N p)).filter
    (fun r => ∀ p∈s,forbidden N p r)
  let arithmetic (N h : ℕ) : ℤ :=
    ((N-18:ℕ):ℤ) - (∑ p∈bases N h,
      ((N/modulus N p * (18*((p+1)/2)^(Nat.log p (2*N)-1)) : ℕ):ℤ)) +
    ∑ s∈(bases N h).powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (((jointBox N s).filter (fun r => 18≤r ∧ r<N)).card : ℤ)
  ∀ {N h : ℕ} (lo : 18≤N),
    estimate N h=arithmetic N h := by
  intro modulus forbidden bases countBelow intersectionTerm residues whole higher estimate jointBox arithmetic N h lo
  unfold estimate arithmetic higher
  congr 1
  · congr 1
    apply sum_congr rfl; intro p hp
    obtain ⟨cap,pr,big,_⟩ := mem_filter.mp hp
    have le := mem_range.mp cap
    have eq := residues_exact pr big (show p≤2*N by omega)
    change (residues N p).card=_ at eq
    unfold whole
    rw [eq]
  · apply sum_congr rfl; intro s hs
    obtain ⟨ss,two,_⟩ := mem_filter.mp hs
    have eq := high_exact lo (h:=h) (mem_powerset.mp ss) two
    change intersectionTerm N s=((jointBox N s).filter (fun r => 18≤r ∧ r<N)).card at eq
    rw [eq]

/-- The product of the local survival densities is bounded below uniformly in the horizon and depth. -/
theorem independent_density :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  ∀ {N h : ℕ} (scale : 18≤N),
    Real.exp (-297) ≤ ∏ p∈bases N h,(1-((residues N p).card:ℝ)/(modulus N p:ℝ)) := by
  intro modulus forbidden bases residues N h scale
  classical
  let P := bases N h
  let w (p : ℕ) : ℝ := (residues N p).card/(modulus N p:ℝ)
  let rate : ℝ := 18/35
  have details {p : ℕ} (hp : p∈P) : p.Prime ∧ 34<p ∧ p≤2*N := by
    obtain ⟨cap,pr,big,_⟩ := mem_filter.mp hp
    exact ⟨pr,big,by have := mem_range.mp cap; omega⟩
  have jpos {p : ℕ} (hp : p∈P) : 1≤Nat.log p (2*N) := Nat.le_log_of_pow_le (details hp).1.one_lt
    (by simpa using (details hp).2.2)
  have coeff {p : ℕ} (hp : p∈P) (j : ℕ) (idx : Nat.log p (2*N)=j+1) :
      w p≤(18*(1/(p:ℝ)))*rate^j := by
    obtain ⟨pr,big,cap⟩ := details hp
    have card := residues_exact pr big cap
    change (residues N p).card=_ at card
    rw [idx,Nat.succ_sub_one] at card
    have bp : 0<(p:ℝ) := by exact_mod_cast pr.pos
    have lim : (((p+1)/2:ℕ):ℝ) ≤ rate*(p:ℝ) := by
      have a : 35*((p+1)/2)≤18*p := by omega
      have b : (35:ℝ)*(((p+1)/2:ℕ):ℝ)≤18*(p:ℝ) := by exact_mod_cast a
      dsimp [rate]; linarith
    dsimp only [w,modulus]
    rw [card,idx,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 18*(rate*p)^j := by gcongr
      _ = _ := by rw [mul_pow]; field_simp
  have nonneg (p : ℕ) : 0≤w p := by dsimp [w]; positivity
  have half {p : ℕ} (hp : p∈P) : w p≤1/2 := by
    let j := Nat.log p (2*N)-1
    have eq : Nat.log p (2*N)=j+1 := by dsimp [j]; have := jpos hp; omega
    have pr := (details hp).1
    have big := (details hp).2.1
    have above : 36≤p := by
      by_contra! small
      have id : p=35 := by omega
      subst p; exact (by decide : ¬ Nat.Prime 35) pr
    have base : (18:ℝ)*(1/(p:ℝ))≤1/2 := by
      have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
      have lower : (36:ℝ)≤p := by exact_mod_cast above
      rw [mul_one_div, div_le_iff₀ pp]; linarith
    have loss : rate^j≤1 := pow_le_one₀ (by norm_num [rate]) (by norm_num [rate])
    exact (coeff hp j eq).trans ((mul_le_mul_of_nonneg_left loss (by positivity)).trans (by simpa using base))
  have total : (∑ p∈P,w p) ≤ 2520/17 := by
    let K := range (2*N+1)
    let S (j : ℕ) := P.filter (fun p => Nat.log p (2*N)-1=j)
    have maps (p : ℕ) (_ : p∈P) : Nat.log p (2*N)-1∈K := mem_range.mpr (by have := Nat.log_le_self p (2*N); omega)
    have shell (j : ℕ) : (∑ p∈S j,w p) ≤ 72*rate^j := by
      have sub : S j ⊆ (range (2*N+1)).filter (fun p => p.Prime ∧ 17<p ∧ Nat.log p (2*N)=j+1) := by
        intro p hp
        obtain ⟨mem,idx⟩ := mem_filter.mp hp
        obtain ⟨pr,big,cap⟩ := details mem
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr,by omega,by have := jpos mem; omega⟩
      have recips := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (1:ℝ)/p) sub (fun _ _ _ => by positivity)).trans
        (prime_shell (2*N) (j+1) (by omega) (by omega))
      calc
        _ ≤ ∑ p∈S j,(18*rate^j)*(1/(p:ℝ)) := by
          apply sum_le_sum; intro p hp
          obtain ⟨mem,idx⟩ := mem_filter.mp hp
          apply (coeff mem j (by have := jpos mem; omega)).trans_eq
          ring
        _ = (18*rate^j)*∑ p∈S j,1/(p:ℝ) := (mul_sum ..).symm
        _ ≤ (18*rate^j)*4 := mul_le_mul_of_nonneg_left recips (by dsimp [rate]; positivity)
        _ = _ := by ring
    have series := (summable_geometric_of_lt_one (by norm_num [rate] : 0≤rate) (by norm_num [rate] : rate<1)).sum_le_tsum K
      (fun j _ => pow_nonneg (by norm_num [rate] : 0≤rate) j)
    rw [tsum_geometric_of_lt_one (by norm_num [rate] : 0≤rate) (by norm_num [rate] : rate<1)] at series
    calc
      _ = ∑ j∈K,∑ p∈S j,w p := (sum_fiberwise_of_maps_to maps w).symm
      _ ≤ ∑ j∈K,72*rate^j := sum_le_sum fun j _ => shell j
      _ = 72*∑ j∈K,rate^j := (mul_sum ..).symm
      _ ≤ 72*(1-rate)⁻¹ := mul_le_mul_of_nonneg_left series (by norm_num)
      _ = _ := by norm_num [rate]
  have logBound (p : ℕ) (hp : p∈P) : -(2*w p)≤Real.log (1-w p) := by
    have wh := half hp
    have wp := nonneg p
    have pos : 0<1-w p := by linarith
    have logle := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [Real.log_inv] at logle
    have div : (1-w p)⁻¹≤1+2*w p := by
      rw [←one_div,div_le_iff₀ pos]
      nlinarith [mul_nonneg wp (by linarith : 0≤1-2*w p)]
    linarith
  have all := sum_le_sum (s:=P) logBound
  simp only [sum_neg_distrib,←Finset.mul_sum] at all
  have positive : 0<∏ p∈P, (1-w p) := Finset.prod_pos fun p hp => by have := half hp; linarith
  change Real.exp (-297) ≤ ∏ p∈P, (1-w p)
  rw [← Real.exp_log positive,Real.exp_le_exp,Real.log_prod (fun p hp => by have := half hp; linarith)]
  linarith

/-- At least exp(-297) of each complete joint period survives. The original interval can be shorter than this period. -/
theorem complete_period :
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  ∀ {N h : ℕ} (lo : 18≤N),
    let P := bases N h
    let M := ∏ p∈P,modulus N p
    Real.exp (-297)*(M:ℝ) ≤ (((range M).filter (fun r => ∀ p∈P, ¬forbidden N p r)).card:ℝ) := by
  intro modulus forbidden bases N h lo
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  intro P M
  have card := joint_counts (s:=P) (h:=h) (N:=N) (by rfl) true
  have count : ((range M).filter (fun r => ∀p∈P,¬forbidden N p r)).card =
      ∏p∈P,(modulus N p-(residues N p).card) := by
    refine Eq.trans ?_ (card.trans ?_)
    · apply congrArg Finset.card; ext r; simp only [mem_filter,if_true]; rfl
    · apply prod_congr rfl; intro p hp; rfl
  rw [count]
  have lower := independent_density (h:=h) lo
  change Real.exp (-297) ≤ ∏ p∈P, (1-((residues N p).card:ℝ)/(modulus N p:ℝ)) at lower
  apply (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg M)).trans_eq
  dsimp only [M]
  simp only [Nat.cast_prod]
  rw [←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have pr := (mem_filter.mp hp).2.1
  have nz : (modulus N p:ℝ)≠0 := by exact_mod_cast (pow_ne_zero (Nat.log p (2*N)) pr.ne_zero)
  have small : (residues N p).card ≤ modulus N p := by
    have sub : residues N p⊆range (modulus N p) := by intro r hr; simp only [residues,mem_filter] at hr; exact hr.1
    simpa only [card_range] using card_le_card sub
  rw [Nat.cast_sub small,sub_mul,one_mul,div_mul_cancel₀ _ nz]

/-- For fixed depth the discarded endpoints of singleton periods have density zero. -/
def H1 : Prop :=
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  ∀ h C : ℕ, ∃ B : ℕ, ∀ N ≥ B,
      C*(∑ p∈bases N h,(residues N p).card)≤N

/-- A lower bound on an explicit signed sum of simultaneous residue counts on dense scales. -/
def H2 : Prop :=
  let top (N : ℕ) := (range N).filter fun n => 18≤n ∧ ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → 2*(n-i)<p^3 → p≤2*((n-i)/p%p)
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let jointBox (N : ℕ) (s : Finset ℕ) := (range (∏ p∈s,modulus N p)).filter
    (fun r => ∀ p∈s,forbidden N p r)
  let arithmetic (N h : ℕ) : ℤ :=
    ((N-18:ℕ):ℤ) - (∑ p∈bases N h,
      ((N/modulus N p * (18*((p+1)/2)^(Nat.log p (2*N)-1)) : ℕ):ℤ)) +
    ∑ s∈(bases N h).powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (((jointBox N s).filter (fun r => 18≤r ∧ r<N)).card : ℤ)
  ∀ C : ℕ, ∃ D B : ℕ, ∀ N≥B,
      N<C*(top N).card → ((top N).card : ℤ)≤D*arithmetic N (depth (4*C*D))

theorem endpoint_errors : H1 := few_singletons

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  let top (N : ℕ) := (range N).filter fun n => 18≤n ∧ ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → 2*(n-i)<p^3 → p≤2*((n-i)/p%p)
  let survivors (N : ℕ) := (top N).filter fun n => ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → p^3≤2*(n-i) →
      ∃ v∈p.digits ((n-i)/p), p≤2*v
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let short (N h : ℕ) := (Ico 18 N).filter fun n => ∀ p∈bases N h, ¬forbidden N p n
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  let intersectionTerm (N : ℕ) (s : Finset ℕ) : ℕ :=
    let M := ∏ p∈s,modulus N p
    let R := (range M).filter fun r => ∀ p∈s, forbidden N p r
    ∑ r∈R, (countBelow N M r-countBelow 18 M r)
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  let whole (N p : ℕ) := (N/modulus N p)*(residues N p).card
  let higher (N h : ℕ) : ℤ :=
    ∑ s∈(bases N h).powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (intersectionTerm N s : ℤ)
  let estimate (N h : ℕ) : ℤ :=
    ((N-18:ℕ):ℤ) - (∑ p∈bases N h, (whole N p : ℤ)) + higher N h
  let jointBox (N : ℕ) (s : Finset ℕ) := (range (∏ p∈s,modulus N p)).filter
    (fun r => ∀ p∈s,forbidden N p r)
  let arithmetic (N h : ℕ) : ℤ :=
    ((N-18:ℕ):ℤ) - (∑ p∈bases N h,
      ((N/modulus N p * (18*((p+1)/2)^(Nat.log p (2*N)-1)) : ℕ):ℤ)) +
    ∑ s∈(bases N h).powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (((jointBox N s).filter (fun r => 18≤r ∧ r<N)).card : ℤ)
  intro small positive C
  obtain ⟨D,B,score⟩ := positive C
  let h := depth (4*C*D)
  obtain ⟨B₁,cost⟩ := small h (4*C*D)
  refine ⟨2*D,max 18 (max B B₁),?_⟩
  intro N hn
  change N<C*(top N).card → (top N).card≤2*D*(survivors N).card
  intro dense
  have lo : 18≤N := by omega
  have posC : 0<C := by by_contra! e; simp [show C=0 by omega] at dense
  have lower := score N (by omega) dense
  change ((top N).card:ℤ) ≤ (D:ℤ)*arithmetic N h at lower
  have eq := arithmetic_eq (h:=h) lo
  change estimate N h=arithmetic N h at eq
  rw [←eq] at lower
  have error := (abs_le.mp (estimate_error (h:=h) lo (by dsimp [h,depth]; omega))).2
  change estimate N h-((short N h).card:ℤ) ≤ (∑ p∈bases N h,(residues N p).card : ℕ) at error
  have marginal := cost N (by omega)
  change 4*C*D*(∑ p∈bases N h,(residues N p).card) ≤ N at marginal
  change N<C*(top N).card at dense
  have deep := deep_loss N (4*C*D) (by omega)
  change 2*(4*C*D)*((short N h) \ survivors N).card≤N at deep
  have inc : (short N h).card ≤ (survivors N).card+((short N h) \ survivors N).card := by
    have cover : short N h ⊆ survivors N ∪ (short N h \ survivors N) := by
      intro n hn; by_cases e : n∈survivors N <;> simp [e,hn]
    exact (card_le_card cover).trans (card_union_le ..)
  have up : estimate N h ≤ ((short N h).card:ℤ)+(∑ p∈bases N h,(residues N p).card : ℕ) := by omega
  have comb := lower.trans (mul_le_mul_of_nonneg_left up (by positivity))
  have nc : (top N).card≤D*((short N h).card+(∑ p∈bases N h,(residues N p).card)) := by exact_mod_cast comb
  have bound := nc.trans (Nat.mul_le_mul_left D (Nat.add_le_add_right inc _))
  apply Nat.le_of_mul_le_mul_left _ posC
  nlinarith only [Nat.mul_le_mul_left (2*C) bound,deep,marginal,dense]

/-- The remaining finite-correlation estimate also follows from the parent retention bound. -/
theorem converse (parent : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2) : H2 := by
  let top (N : ℕ) := (range N).filter fun n => 18≤n ∧ ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → 2*(n-i)<p^3 → p≤2*((n-i)/p%p)
  let survivors (N : ℕ) := (top N).filter fun n => ∀ i<18,
    ∀ p∈(n-i).primeFactors, 34<p → p^3≤2*(n-i) →
      ∃ v∈p.digits ((n-i)/p), p≤2*v
  let modulus (N p : ℕ) := p^(Nat.log p (2*N))
  let forbidden (N p n : ℕ) : Prop := n%p<18 ∧
    ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a
  let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h
  let short (N h : ℕ) := (Ico 18 N).filter fun n => ∀ p∈bases N h, ¬forbidden N p n
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let countBelow (X M r : ℕ) := (X+(M-1-r))/M
  let intersectionTerm (N : ℕ) (s : Finset ℕ) : ℕ :=
    let M := ∏ p∈s,modulus N p
    let R := (range M).filter fun r => ∀ p∈s, forbidden N p r
    ∑ r∈R, (countBelow N M r-countBelow 18 M r)
  let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))
  let whole (N p : ℕ) := (N/modulus N p)*(residues N p).card
  let higher (N h : ℕ) : ℤ :=
    ∑ s∈(bases N h).powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (intersectionTerm N s : ℤ)
  let estimate (N h : ℕ) : ℤ :=
    ((N-18:ℕ):ℤ) - (∑ p∈bases N h, (whole N p : ℤ)) + higher N h
  let jointBox (N : ℕ) (s : Finset ℕ) := (range (∏ p∈s,modulus N p)).filter
    (fun r => ∀ p∈s,forbidden N p r)
  let arithmetic (N h : ℕ) : ℤ :=
    ((N-18:ℕ):ℤ) - (∑ p∈bases N h,
      ((N/modulus N p * (18*((p+1)/2)^(Nat.log p (2*N)-1)) : ℕ):ℤ)) +
    ∑ s∈(bases N h).powerset.filter (fun s => 2 ≤ s.card ∧ s.card≤18*(h-1)),
      (-1:ℤ)^s.card * (((jointBox N s).filter (fun r => 18≤r ∧ r<N)).card : ℤ)
  intro C
  obtain ⟨D,B,keep⟩ := parent C
  let h := depth (4*C*(2*D))
  obtain ⟨B₁,cost⟩ := few_singletons h (2*C*D)
  refine ⟨2*D,max 18 (max B B₁),?_⟩
  intro N hn dense
  have lo : 18≤N := by omega
  have posC : 0<C := by by_contra! e; simp [show C=0 by omega] at dense
  have exactKeep := keep N (by omega) dense
  change (top N).card≤D*(survivors N).card at exactKeep
  have sub : survivors N ⊆ short N h := by
    intro n hn
    obtain ⟨ht,_⟩ := mem_filter.mp hn
    obtain ⟨hr,start,_⟩ := mem_filter.mp ht
    have lt := mem_range.mp hr
    have all := (all_sites start lt).mp hn
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨start,lt⟩,?_⟩
    intro p hp
    obtain ⟨cap,pr,big,_⟩ := mem_filter.mp hp
    exact all p pr big (by have := mem_range.mp cap; omega)
  have lower := exactKeep.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  have er := (abs_le.mp (estimate_error (h:=h) lo (by dsimp [h,depth]; omega))).1
  change -(↑(∑ p∈bases N h,(residues N p).card):ℤ) ≤ estimate N h-((short N h).card:ℤ) at er
  have b : ((short N h).card:ℤ)≤estimate N h+(∑ p∈bases N h,(residues N p).card : ℕ) := by omega
  have total := (show ((top N).card:ℤ)≤D*((short N h).card:ℤ) by exact_mod_cast lower).trans
    (mul_le_mul_of_nonneg_left b (by positivity))
  have cost' : (2*(C:ℤ)*D)*(∑ p∈bases N h,(residues N p).card : ℕ)≤N := by exact_mod_cast cost N (by omega)
  have dense' : (N:ℤ)<C*((top N).card:ℤ) := by exact_mod_cast dense
  change ((top N).card:ℤ)≤(2*D:ℕ)*arithmetic N h
  have eq := arithmetic_eq (h:=h) lo
  change estimate N h=arithmetic N h at eq
  rw [←eq]
  push_cast
  apply (mul_le_mul_iff_right₀ (show (0:ℤ)<C by exact_mod_cast posC)).mp
  nlinarith only [mul_le_mul_of_nonneg_right total (show (0:ℤ)≤2*C by positivity),cost',dense']
end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2
