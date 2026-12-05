import FormalConjectures.OEIS.«108866»

/-!
# Two-digit tests for the weighted harmonic primality criterion

Credit: @julianibarz. The prime and parity arguments are adapted from
OeisA108866.conjecture.R1 by @marcusbuffett. The prime congruence is described
by F. Bencherif, R. Chellal and S. Zerroukhat in Amelioration of Glaisher's
Congruence (2016), https://hal.science/hal-01341168.
-/

namespace OMA.R_OeisA108866_conjecture_R2

open Finset OeisA108866

private lemma binomialIdentity (n : ℕ) :
    let S (n : ℕ) : ℚ := ∑ k ∈ range n, (2:ℚ)^(k+1) / (k+1:ℚ)
    let summand (n k : ℕ) : ℚ := (1 + (n.choose k : ℚ)) / (k:ℚ)
    S n = ∑ k ∈ range n, summand n (k+1) := by
  intro S summand
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have diff (k : ℕ) : summand (n+1) (k+1) = summand n (k+1) +
        ((n+1).choose (k+1):ℚ) / (n+1:ℚ) := by
      have h : (n+1:ℚ) * (n.choose k : ℚ) =
          ((n+1).choose (k+1) : ℚ) * (k+1:ℚ) := by exact_mod_cast Nat.add_one_mul_choose_eq n k
      unfold summand
      rw [Nat.choose_succ_succ']
      push_cast
      rw [Nat.choose_succ_succ'] at h
      push_cast at h
      field_simp
      linarith
    have hsum : (∑ k ∈ range n, ((n+1).choose (k+1):ℚ)) + 2 = 2^(n+1) := by
      have h := Nat.sum_range_choose (n+1)
      rw [sum_range_succ', sum_range_succ] at h
      simp at h
      exact_mod_cast (by omega : (∑ k ∈ range n, (n+1).choose (k+1)) + 2 = 2^(n+1))
    rw [show S (n+1) = S n + (2:ℚ)^(n+1)/(n+1:ℚ) by simp [S, sum_range_succ]]
    rw [ih, sum_range_succ]
    simp_rw [diff]
    rw [sum_add_distrib, ← sum_div]
    simp [summand, Nat.choose_self]
    field_simp
    linarith

private lemma unpaired {n : ℕ} (hn : 0 < n) :
    let summand (n k : ℕ) : ℚ := (1 + (n.choose k : ℚ)) / (k:ℚ)
    ratExpression n = ∑ k ∈ range (n-1), summand n (k+1) := by
  intro summand
  let S (n : ℕ) : ℚ := ∑ k ∈ range n, (2:ℚ)^(k+1) / (k+1:ℚ)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (if m+1 > 0 then (-2:ℚ)/(m+1:ℕ) + S (m+1) else 0) = _
  rw [if_pos (by omega)]
  have hb : S (m+1) = ∑ k ∈ range (m+1), summand (m+1) (k+1) := binomialIdentity _
  rw [hb, sum_range_succ]
  simp [summand]
  ring

private lemma pairing {n : ℕ} (hn : 0 < n) :
    let paired (n k : ℕ) : ℚ := (1+(n.choose k:ℚ)) / ((k:ℚ) * ((n-k:ℕ):ℚ))
    2 * ratExpression n = (n:ℚ) * ∑ j ∈ range (n-1), paired n (j+1) := by
  intro paired
  let summand (n k : ℕ) : ℚ := (1 + (n.choose k : ℚ)) / (k:ℚ)
  rw [two_mul, unpaired hn]
  conv_lhs => rhs; rw [← sum_range_reflect]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have sk : n - 1 - 1 - j + 1 = n - (j+1) := by omega
  rw [sk]
  dsimp only [summand,paired]
  rw [Nat.choose_symm (by omega : j+1 ≤ n)]
  have e : ((n-(j+1):ℕ):ℚ) = (n:ℚ) - (j+1) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hne : ((n-(j+1):ℕ):ℚ) ≠ 0 := by exact_mod_cast (by omega : n-(j+1) ≠ 0)
  push_cast
  field_simp
  rw [e]
  ring

private lemma res_add {p : ℕ} [Fact p.Prime] {x y : ℚ} {a b : ZMod p} :
    let Res (p : ℕ) [Fact p.Prime] (x : ℚ) (z : ZMod p) : Prop :=
      ¬ p ∣ x.den ∧ (x : ZMod p) = z
    Res p x a → Res p y b → Res p (x+y) (a+b) := by
  intro Res hx hy
  refine ⟨fun hd => (Fact.out : p.Prime).dvd_mul.mp (hd.trans (Rat.add_den_dvd x y)) |>.elim hx.1 hy.1, ?_⟩
  rw [Rat.cast_add_of_ne_zero (by simpa [ZMod.natCast_eq_zero_iff] using hx.1)
    (by simpa [ZMod.natCast_eq_zero_iff] using hy.1), hx.2, hy.2]

private lemma res_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod p) :
    let Res (p : ℕ) [Fact p.Prime] (x : ℚ) (z : ZMod p) : Prop :=
      ¬ p ∣ x.den ∧ (x : ZMod p) = z
    (∀ i ∈ s, Res p (f i) (g i)) → Res p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro Res h
  classical
  induction s using Finset.induction_on with
  | empty => simp [Res, (Fact.out : p.Prime).not_dvd_one]
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact res_add (h _ (by simp)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma res_frac {p : ℕ} [Fact p.Prime] (a b : ℕ) (hb : ¬p ∣ b) :
    let Res (p : ℕ) [Fact p.Prime] (x : ℚ) (z : ZMod p) : Prop :=
      ¬ p ∣ x.den ∧ (x : ZMod p) = z
    Res p ((a:ℚ)/b) ((a:ZMod p)/b) := by
  intro Res
  have hz := (ZMod.natCast_eq_zero_iff b p).not.mpr hb
  have d : (((a:ℚ)/b).den : ℤ) ∣ (b:ℤ) := by
    simpa [Rat.divInt_eq_div] using Rat.den_dvd (a:ℤ) (b:ℤ)
  refine ⟨fun h => hb (h.trans (by exact_mod_cast d)), ?_⟩
  rw [Rat.cast_div_of_ne_zero (by simp) (by simpa using hz)]
  simp

private lemma inverseSquares {p : ℕ} [Fact p.Prime] (hp : 3 < p) : ∑ i ∈ range p, ((i:ZMod p)⁻¹)^2 = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  have eqf (i : Fin p) : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
    cases p with
    | zero => omega
    | succ p => exact (Fin.cast_val_eq_self _).symm
  simp_rw [← eqf]
  calc
    _ = ∑ v : ZMod p, v⁻¹^2 := Equiv.sum_comp (ZMod.finEquiv p).toEquiv _
    _ = ∑ v : ZMod p, v^2 := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun v => v^2)
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)

private lemma pairedRes {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let paired (n k : ℕ) : ℚ := (1+(n.choose k:ℚ)) / ((k:ℚ) * ((n-k:ℕ):ℚ))
    let Res (p : ℕ) [Fact p.Prime] (x : ℚ) (z : ZMod p) : Prop :=
      ¬ p ∣ x.den ∧ (x : ZMod p) = z
    Res p (∑ j ∈ range (p-1), paired p (j+1)) 0 := by
  intro paired Res
  have hs (j : ℕ) (hj : j ∈ range (p-1)) :
      Res p (paired p (j+1)) (-(((j+1:ℕ):ZMod p)⁻¹)^2) := by
    have hj' := mem_range.mp hj
    let k := j+1
    have hk : 0 < k ∧ k < p := by dsimp [k]; omega
    have hd := (Fact.out : p.Prime).dvd_choose_self hk.1.ne' hk.2
    have hmk : ¬ p ∣ k*(p-k) := by
      rw [(Fact.out : p.Prime).dvd_mul]
      exact not_or_intro (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h := res_frac (1+p.choose k) (k*(p-k)) hmk
    change Res p (paired p k) (-((k:ZMod p)⁻¹)^2)
    unfold paired
    push_cast at h
    rw [(ZMod.natCast_eq_zero_iff ..).mpr hd, (Nat.cast_sub hk.2.le : ((p-k:ℕ):ZMod p) = _), ZMod.natCast_self, zero_sub] at h
    simpa [div_eq_mul_inv, pow_two] using h
  have hh := res_sum (range (p-1)) _ _ hs
  rw [sum_neg_distrib] at hh
  have he : p = (p-1)+1 := by omega
  have hh' := inverseSquares (p:=p) hp
  conv at hh' => lhs; arg 1; rw [he]
  rw [sum_range_succ'] at hh'
  simp only [Nat.cast_zero, inv_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hh'
  rw [hh', neg_zero] at hh
  exact hh

private lemma val_num_iff {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) {e : ℕ} (he : 0 < e) : p^e ∣ x.num.natAbs ↔ (e:ℤ) ≤ padicValRat p x := by
  have hp : p.Prime := Fact.out
  have hnum : x.num.natAbs ≠ 0 := by simpa using (Rat.num_ne_zero.mpr hx)
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hnum, padicValRat_def, padicValInt]
  by_cases hden : p ∣ x.den
  · have hu : ¬ p ∣ x.num.natAbs := fun d => hp.not_dvd_one
      ((Nat.dvd_gcd d hden).trans (by simp [x.reduced.gcd_eq_one]))
    rw [padicValNat.eq_zero_of_not_dvd hu]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hden]
    omega

private lemma positive_of_res_zero {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    let Res (p : ℕ) [Fact p.Prime] (x : ℚ) (z : ZMod p) : Prop :=
      ¬ p ∣ x.den ∧ (x : ZMod p) = z
    Res p x 0 → 0 < padicValRat p x := by
  intro Res hz
  have hd : (x.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hz.1
  have hn := hz.2
  rw [Rat.cast_def, div_eq_zero_iff] at hn
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hn.resolve_right hd)
  have hV : p^1 ∣ x.num.natAbs := by simpa [← Int.natCast_dvd] using hv
  have := (val_num_iff hx (by decide : 0 < 1)).mp hV
  omega

private theorem prime_congruence {p : ℕ} [Fact p.Prime] (hp : 3 < p) : (ratExpression p).num ≡ 0 [ZMOD (p^2:ℤ)] := by
  let paired (n k : ℕ) : ℚ := (1+(n.choose k:ℚ)) / ((k:ℚ) * ((n-k:ℕ):ℚ))
  rw [Int.modEq_zero_iff_dvd]
  by_cases hzero : ratExpression p = 0
  · simp [hzero]
  let t := ∑ j ∈ range (p-1), paired p (j+1)
  have h : 2 * ratExpression p = (p:ℚ) * t := pairing (by omega)
  have ht : t ≠ 0 := by intro hz; rw [hz, mul_zero] at h; exact hzero (by linarith)
  have hv := positive_of_res_zero ht (pairedRes hp)
  have hV := congrArg (padicValRat p) h
  have hpp := (Fact.out : p.Prime)
  rw [padicValRat.mul (by norm_num) hzero, padicValRat.mul (by exact_mod_cast hpp.ne_zero) ht,
    padicValRat.self hpp.one_lt] at hV
  have h2 : padicValRat p 2 = 0 := by
    change padicValRat p ((2:ℕ):ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))]
    rfl
  rw [h2] at hV
  have hv' := (val_num_iff (p:=p) hzero (by decide : 0 < 2)).mpr (by omega)
  simpa [← Int.natCast_dvd] using hv'

private lemma S_pos {n : ℕ} (hn : 0 < n) :
    let S (n : ℕ) : ℚ := ∑ k ∈ range n, (2:ℚ)^(k+1) / (k+1:ℚ)
    0 < S n := by
  intro S
  apply sum_pos (fun _ _ => by positivity)
  exact ⟨0, mem_range.mpr hn⟩

private lemma expression_pos {n : ℕ} (hn : 1 < n) : 0 < ratExpression n := by
  let summand (n k : ℕ) : ℚ := (1 + (n.choose k : ℚ)) / (k:ℚ)
  rw [unpaired (by omega)]
  apply sum_pos
  · intro k hk
    dsimp only [summand]
    positivity
  · exact ⟨0, mem_range.mpr (by omega)⟩

private theorem even_valuation {n : ℕ} (hn : 1 < n) (he : 2 ∣ n) : padicValRat 2 (ratExpression n) = 1 - (padicValNat 2 n : ℤ) := by
  let S (n : ℕ) : ℚ := ∑ k ∈ range n, (2:ℚ)^(k+1) / (k+1:ℚ)
  have hn0 : 0 < n := by omega
  have hq : (n:ℚ) ≠ 0 := by positivity
  have htwo : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
  have hpos : 0 < padicValRat 2 (S n) := by
    apply padicValRat.sum_pos_of_pos _ (S_pos hn0).ne'
    intro i hi
    rw [padicValRat.div (by positivity) (by positivity), padicValRat.pow,
      htwo]
    rw [← Nat.cast_add_one]
    rw [padicValRat.of_nat]
    have hlt := (padicValNat_le_nat_log (p:=2) (i+1)).trans_lt (Nat.log_lt_self _ (by omega))
    omega
  have hnon := (expression_pos hn).ne'
  have hS := (S_pos hn0).ne'
  have hv := one_le_padicValNat_of_dvd hn0.ne' he
  have hA : padicValRat 2 ((-2:ℚ)/n) = 1 - (padicValNat 2 n : ℤ) := by
    rw [padicValRat.div (by norm_num) hq, padicValRat.neg,
      htwo, padicValRat.of_nat]
  have hre : ratExpression n = (-2:ℚ)/n + S n := by simp [ratExpression, hn0, S]
  rw [hre] at hnon ⊢
  rw [padicValRat.add_eq_of_lt hnon (div_ne_zero (by norm_num) hq) hS (by rw [hA]; omega), hA]

private lemma even_excluded {n : ℕ} (hn : 1 < n) (he : 2 ∣ n) : ¬ (ratExpression n).num ≡ 0 [ZMOD (n^2:ℤ)] := by
  rw [Int.modEq_zero_iff_dvd]
  intro hh
  have hd : 2 ∣ (ratExpression n).num.natAbs := by
    have he' : (2:ℤ) ∣ (n:ℤ) := by exact_mod_cast he
    have d := he'.trans ((dvd_pow_self (n:ℤ) (by decide : 2 ≠ 0)).trans hh)
    simpa [← Int.natCast_dvd] using d
  have hv := (val_num_iff (p:=2) (expression_pos hn).ne' (by decide : 0 < 1)).mp (by simpa using hd)
  rw [even_valuation hn he] at hv
  have := one_le_padicValNat_of_dvd (by omega : n ≠ 0) he
  omega

private lemma dvd_num_iff {p r : ℕ} [Fact p.Prime] (hr : 0 < r) (x : ℚ) :
    p ^ r ∣ x.num.natAbs ↔ x = 0 ∨ (r : ℤ) ≤ padicValRat p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [val_num_iff hx hr, or_iff_right hx]

private lemma dvd_num_add {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {x y : ℚ}
    (hx : p ^ r ∣ x.num.natAbs) (hy : p ^ r ∣ y.num.natAbs) :
    p ^ r ∣ (x + y).num.natAbs := by
  rw [dvd_num_iff hr] at hx hy ⊢
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · simpa using Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy))

-- Raising a Fermat congruence to a multiple of p^v gains v powers of p.
private lemma power_difference {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p : ℤ) ^ (padicValNat p k + 1) ∣ (2 : ℤ) ^ (p * k) - 2 ^ k := by
  let v := padicValNat p k
  have hv : p ^ v ∣ k := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hk).mpr le_rfl
  obtain ⟨m, hm⟩ := hv
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hmem : (p : ℤ) ∈ I := Ideal.subset_span (by simp)
  have hbase : (2 : ℤ) ^ p ≡ (2 : ℤ) [SMOD I] := by
    rw [SModEq.sub_mem, Ideal.mem_span_singleton]
    exact (Int.ModEq.pow_prime_eq_self hp 2).symm.dvd
  have hpow := hbase.pow_pow_add_one hmem v
  rw [Ideal.span_singleton_pow] at hpow
  have h := SModEq.sub_mem.mp (hpow.pow m)
  rw [Ideal.mem_span_singleton] at h
  have h' : (p : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ (p * (p ^ v * m)) - 2 ^ (p ^ v * m) := by
    simpa only [← pow_mul, mul_assoc] using h
  rwa [← hm] at h'

private lemma multiple_term {p k e : ℕ} [Fact p.Prime] (hk : 0 < k) :
    p ^ (e + 1) ∣
      ((p : ℚ) ^ (e + 1) * (2 ^ (p * k) / ((p * k : ℕ) : ℚ)) -
        (p : ℚ) ^ e * (2 ^ k / (k : ℚ))).num.natAbs := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hkq : (k : ℚ) ≠ 0 := by positivity
  let z : ℤ := 2 ^ (p * k) - 2 ^ k
  have heq : (p : ℚ) ^ (e + 1) * (2 ^ (p * k) / ((p * k : ℕ) : ℚ)) -
        (p : ℚ) ^ e * (2 ^ k / (k : ℚ)) = (p : ℚ) ^ e * ((z : ℚ) / k) := by
    simp only [z, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Nat.cast_mul, pow_succ _ e]
    field_simp
  rw [heq, dvd_num_iff (Nat.succ_pos _)]
  by_cases hz : z = 0
  · simp [hz]
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have hd : p ^ (padicValNat p k + 1) ∣ (z : ℚ).num.natAbs := by
    rw [Rat.num_intCast, ← Int.natCast_dvd, Nat.cast_pow]
    exact power_difference hp hk.ne'
  have hv := ((val_num_iff hzq (Nat.succ_pos _)).mp hd)
  right
  rw [padicValRat.mul (pow_ne_zero _ hpq) (div_ne_zero hzq hkq),
    padicValRat.div hzq hkq, padicValRat.pow, padicValRat.self hp.one_lt,
    padicValRat.of_nat]
  omega

private lemma nonmultiple_term {p k e : ℕ} [Fact p.Prime] (hk : 0 < k) (hpk : ¬ p ∣ k) :
    p ^ (e + 1) ∣ ((p : ℚ) ^ (e + 1) * (2 ^ k / (k : ℚ))).num.natAbs := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [dvd_num_iff (Nat.succ_pos _)]
  right
  rw [padicValRat.mul (pow_ne_zero _ hpq) (by positivity),
    padicValRat.div (by positivity) (by positivity), padicValRat.pow,
    padicValRat.self hp.one_lt, ← Nat.cast_ofNat (R := ℚ) (n := 2), ← Nat.cast_pow,
    padicValRat.of_nat, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hpk]
  omega

-- Pair the index p * k with k in the shorter sum. The other terms vanish at this precision.
private lemma sum_descent {p : ℕ} [Fact p.Prime] (e n : ℕ) :
    let S (n : ℕ) : ℚ := ∑ i ∈ range n, (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ)
    p ^ (e + 1) ∣ ((p : ℚ) ^ (e + 1) * S n - (p : ℚ) ^ e * S (n / p)).num.natAbs := by
  intro S
  have hp : p.Prime := Fact.out
  have split (x : ℕ) : S (x + 1) = S x + (2 : ℚ) ^ (x + 1) / (x + 1 : ℚ) := by
    simp [S, sum_range_succ]
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [split, mul_add]
    by_cases h : p ∣ n + 1
    · rw [Nat.succ_div_of_dvd h, split, mul_add, add_sub_add_comm]
      apply dvd_num_add (Nat.succ_pos _) ih
      have he : p * (n / p + 1) = n + 1 := by
        rw [← Nat.succ_div_of_dvd h, Nat.mul_div_cancel' h]
      simpa only [he, Nat.cast_add, Nat.cast_one] using
        (multiple_term (p := p) (k := n / p + 1) (e := e) (Nat.succ_pos _))
    · rw [Nat.succ_div_of_not_dvd h, add_sub_right_comm]
      apply dvd_num_add (Nat.succ_pos _) ih
      simpa only [Nat.cast_add, Nat.cast_one] using
        (nonmultiple_term (p := p) (k := n + 1) (e := e) (Nat.succ_pos _) h)

private lemma dvd_num_of_difference {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {x y : ℚ}
    (hx : p ^ r ∣ x.num.natAbs) (hd : p ^ r ∣ (x - y).num.natAbs) :
    p ^ r ∣ y.num.natAbs := by
  have hd' : p ^ r ∣ (-(x - y)).num.natAbs := by
    simpa only [Rat.num_neg_eq_neg_num, Int.natAbs_neg] using hd
  simpa using dvd_num_add hr hx hd'

private lemma sum_remove {p r t : ℕ} [Fact p.Prime] (hr : 0 < r) (ht : r ≤ t + 1) (b n : ℕ) :
    let S (n : ℕ) : ℚ := ∑ i ∈ range n, (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ)
    p ^ r ∣ ((p : ℚ) ^ (t + b) * S n - (p : ℚ) ^ t * S (n / p ^ b)).num.natAbs := by
  intro S
  induction b generalizing n with
  | zero => simp
  | succ b ih =>
    have hstep := (pow_dvd_pow p (by omega : r ≤ t + b + 1)).trans (sum_descent (p := p) (t + b) n)
    change p ^ r ∣ ((p : ℚ) ^ (t + b + 1) * S n - (p : ℚ) ^ (t + b) * S (n / p)).num.natAbs at hstep
    have hrest := ih (n / p)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hrest
    simpa only [sub_add_sub_cancel, Nat.add_succ] using dvd_num_add hr hstep hrest

-- When p^b divides n, the correction term is identical at both scales.
private lemma expression_remove {p r t b n : ℕ} [Fact p.Prime] (hr : 0 < r) (ht : r ≤ t + 1)
    (hn : 0 < n) (h : p ^ b ∣ n) :
    p ^ r ∣ ((p : ℚ) ^ (t + b) * ratExpression n -
      (p : ℚ) ^ t * ratExpression (n / p ^ b)).num.natAbs := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he := Nat.mul_div_cancel' h
  have hdiv : 0 < n / p ^ b := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at he
    omega
  have heq : (n : ℚ) = (p : ℚ) ^ b * ((n / p ^ b : ℕ) : ℚ) := by exact_mod_cast he.symm
  have hc : (p : ℚ) ^ (t + b) * ((-2 : ℚ) / n) =
      (p : ℚ) ^ t * ((-2 : ℚ) / ((n / p ^ b : ℕ) : ℚ)) := by
    conv_lhs => rw [heq, pow_add]
    field_simp
  simp only [ratExpression, if_pos hn, if_pos hdiv, mul_add, hc, add_sub_add_left_eq_sub]
  exact sum_remove hr ht b n

private lemma scale_num {p r a : ℕ} [Fact p.Prime] (hr : 0 < r) {x : ℚ}
    (hx : p ^ r ∣ x.num.natAbs) :
    p ^ (r + a) ∣ ((p : ℚ) ^ a * x).num.natAbs := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [dvd_num_iff (by omega : 0 < r + a)]
  rcases (dvd_num_iff hr x).mp hx with rfl | h
  · simp
  right
  have hxne : x ≠ 0 := by rintro rfl; simp at h; omega
  rw [padicValRat.mul (pow_ne_zero _ hpq) hxne, padicValRat.pow, padicValRat.self hp.one_lt]
  omega

private lemma factor_squared {p n a : ℕ} (h : p ^ a ∣ n)
    (hpass : (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)]) :
    p ^ (2 * a) ∣ (ratExpression n).num.natAbs := by
  have h' : (p : ℤ) ^ a ∣ (n : ℤ) := by exact_mod_cast h
  rw [Int.modEq_zero_iff_dvd] at hpass
  rw [← Int.natCast_dvd, Nat.cast_pow, mul_comm 2, pow_mul]
  exact (pow_dvd_pow_of_dvd h' 2).trans hpass

private lemma prime_power_test {p : ℕ} [Fact p.Prime] {e c : ℕ}
    (he : 0 < e) (hc : c ≤ e) (hr : c + 1 ≤ 3 * e)
    (hpass : (ratExpression (p ^ e)).num ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ) ^ 2]) :
    p ^ (c + 1) ∣ ((p : ℚ) ^ c * ratExpression (p ^ c)).num.natAbs := by
  have hp : p.Prime := Fact.out
  have hval := factor_squared (p := p) (a := e) dvd_rfl hpass
  have hscaled := scale_num (a := e) (by omega : 0 < 2 * e) hval
  have horig : p ^ (c + 1) ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs :=
    (pow_dvd_pow p (by omega : c + 1 ≤ 2 * e + e)).trans hscaled
  have hd := expression_remove (p := p) (t := c) (b := e - c) (n := p ^ e)
    (Nat.succ_pos c) le_rfl (pow_pos hp.pos e) (pow_dvd_pow p (by omega))
  rw [show c + (e - c) = e by omega, Nat.pow_div (by omega : e - c ≤ e) hp.pos,
    show e - (e - c) = c by omega] at hd
  exact dvd_num_of_difference (Nat.succ_pos c) horig hd

private lemma short_prefix {p n r t : ℕ} [Fact p.Prime] (hr : 0 < r) (hrt : r ≤ t + 1)
    (ht : t ≤ Nat.log p n) (hn : 0 < n) (hpdiv : p ∣ n)
    (hpass : (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)]) :
    let d := Nat.log p n
    let S (m : ℕ) : ℚ := ∑ i ∈ range m, (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ)
    p ^ r ∣ ((p : ℚ) ^ t * S (n / p ^ (d - t)) +
      (p : ℚ) ^ d * ((-2 : ℚ) / n)).num.natAbs := by
  intro d S
  change t ≤ d at ht
  have h := sum_remove (p := p) hr hrt (d - t) n
  change p ^ r ∣ ((p : ℚ) ^ (t + (d - t)) * S n -
    (p : ℚ) ^ t * S (n / p ^ (d - t))).num.natAbs at h
  rw [show t + (d - t) = d by omega] at h
  have hnum : p ^ 2 ∣ (ratExpression n).num.natAbs := by
    simpa using factor_squared (a := 1) (by simpa using hpdiv) hpass
  have hv := (pow_dvd_pow p (by omega : r ≤ 2 + d)).trans (scale_num (a := d) (by omega) hnum)
  have hf : (p : ℚ) ^ d * ratExpression n -
      ((p : ℚ) ^ t * S (n / p ^ (d - t)) + (p : ℚ) ^ d * ((-2 : ℚ) / n)) =
      (p : ℚ) ^ d * S n - (p : ℚ) ^ t * S (n / p ^ (d - t)) := by
    change (p : ℚ) ^ d * (if 0 < n then (-2 : ℚ) / n + S n else 0) - _ = _
    rw [if_pos hn]
    ring
  exact dvd_num_of_difference hr hv (hf ▸ h)

private lemma three_excluded {n : ℕ} (hn : 3 < n) (hodd : ¬ 2 ∣ n) (h3 : 3 ∣ n)
    (hpass : (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)]) : False := by
  let d := Nat.log 3 n
  let m := n / 3 ^ d
  let S (m : ℕ) : ℚ := ∑ i ∈ range m, (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ)
  have hpow : 0 < (3 : ℕ) ^ d := by positivity
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hpow).mpr (by
    simpa using Nat.pow_log_le_self 3 (by omega : n ≠ 0))
  have hm' : m < 3 := (Nat.div_lt_iff_lt_mul hpow).mpr (by
    simpa [pow_succ', d] using Nat.lt_pow_succ_log_self (by omega : 1 < 3) n)
  have hold : 3 ^ 1 ∣ (S m + (3 : ℚ) ^ d * ((-2 : ℚ) / n)).num.natAbs := by
    simpa [S, d, m] using short_prefix (p := 3) (r := 1) (t := 0)
      (by omega) le_rfl (Nat.zero_le _) (by omega) h3 hpass
  by_cases hd : 3 ^ d ∣ n
  · have he : 3 ^ d * m = n := Nat.mul_div_cancel' hd
    have hone : m = 1 := by
      by_contra hne
      have htwo : m = 2 := by omega
      rw [htwo, mul_comm] at he
      exact hodd ⟨_, he.symm⟩
    rw [hone, mul_one] at he
    have hd2 : 2 ≤ d := by
      by_contra! h
      interval_cases d <;> norm_num at he <;> omega
    rw [← he] at hpass
    have h := prime_power_test (p := 3) (c := 2) (by omega) hd2 (by omega) hpass
    have hbase : ¬ 3 ^ (2 + 1) ∣ ((3 : ℚ) ^ 2 * ratExpression (3 ^ 2)).num.natAbs := by
      norm_num [ratExpression, Finset.sum_range_succ]
    exact hbase h
  · have hval : padicValNat 3 n < d := by
      exact lt_of_not_ge fun h => hd ((Nat.pow_dvd_iff_le_padicValNat (by omega) (by omega)).mpr h)
    have hcorr : 3 ^ 1 ∣ ((3 : ℚ) ^ d * ((-2 : ℚ) / n)).num.natAbs := by
      have hnq : (n : ℚ) ≠ 0 := by positivity
      have htwo : padicValRat 3 (-2) = 0 := by
        rw [padicValRat.neg]
        change padicValRat 3 ((2 : ℕ) : ℚ) = 0
        rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
        rfl
      have hthree : padicValRat 3 (3 : ℚ) = 1 :=
        padicValRat.self (p := 3) (by omega)
      rw [dvd_num_iff (by omega : 0 < 1)]
      right
      rw [padicValRat.mul (by positivity) (div_ne_zero (by norm_num) hnq),
        padicValRat.div (by norm_num) hnq, padicValRat.pow, hthree, padicValRat.of_nat, htwo]
      omega
    have hsum : 3 ^ 1 ∣ (S m).num.natAbs :=
      dvd_num_of_difference (by omega) hold (by simpa using hcorr)
    rcases (show m = 1 ∨ m = 2 by omega) with he | he <;>
      norm_num [he, S, Finset.sum_range_succ] at hsum

/-- For each prime above three, find a finite cutoff for the scaled numerator test on its powers.
    Below the cutoff use the full local precision, and at the cutoff use only c + 1 digits. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p →
    ∃ c : ℕ, 2 ≤ c ∧
      (∀ e : ℕ, 2 ≤ e → e < c →
        ¬ p ^ (3 * e) ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs) ∧
      ¬ p ^ (c + 1) ∣ ((p : ℚ) ^ c * ratExpression (p ^ c)).num.natAbs

/-- For numbers with multiple prime divisors, only those passing a two-digit prefix test at
    every prime divisor can remain. The sum for p uses fewer than p squared terms. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ 2 ∣ n → ¬ 3 ∣ n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      let d := Nat.log p n
      let S (m : ℕ) : ℚ := ∑ i ∈ range m, (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ)
      p ^ 2 ∣ ((p : ℚ) * S (n / p ^ (d - 1)) +
        (p : ℚ) ^ d * ((-2 : ℚ) / n)).num.natAbs) →
    ¬ (n : ℤ) ^ 2 ∣ (ratExpression n).num

theorem main : H1 → H2 → type_of% @OeisA108866.conjecture := by
  intro hpower hmixed n hn
  constructor
  · intro hpass
    by_contra hcomposite
    have h2 : ¬ 2 ∣ n := fun hd => even_excluded (by omega) hd hpass
    have h3 : ¬ 3 ∣ n := fun hd => three_excluded hn h2 hd hpass
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hunique : ∀ q : ℕ, q.Prime → q ∣ n → q = p
    · have hpgt : 3 < p := by
        have hle := hp.two_le
        by_contra! h
        interval_cases p
        · exact h2 hpd
        · exact h3 hpd
      let e := n.primeFactorsList.length
      have heq : n = p ^ e := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (hunique _)
      have he : 2 ≤ e := by
        rcases (show 2 ≤ e ∨ e = 0 ∨ e = 1 by omega) with h | h | h
        · exact h
        · rw [h, pow_zero] at heq
          omega
        · rw [h, pow_one] at heq
          exact (hcomposite (heq ▸ hp)).elim
      rw [heq] at hpass
      obtain ⟨c, _, hsmall, hcutoff⟩ := hpower p hp hpgt
      by_cases h : e < c
      · apply hsmall e he h
        have hval := factor_squared (p := p) (a := e) dvd_rfl hpass
        have hscaled := scale_num (a := e) (by omega : 0 < 2 * e) hval
        simpa only [show 2 * e + e = 3 * e by omega] using hscaled
      · exact hcutoff (prime_power_test (by omega) (by omega) (by omega) hpass)
    · push Not at hunique
      obtain ⟨q, hq, hqd, hne⟩ := hunique
      apply hmixed n hn h2 h3 ⟨p, q, hp, hq, hne.symm, hpd, hqd⟩
      · intro q hq hqd
        let _ : Fact q.Prime := ⟨hq⟩
        have hlog := Nat.log_pos hq.one_lt (Nat.le_of_dvd (by omega : 0 < n) hqd)
        simpa only [pow_one] using short_prefix (p := q) (r := 2) (t := 1)
          (by omega) le_rfl hlog (by omega) hqd hpass
      · exact Int.modEq_zero_iff_dvd.mp hpass
  · intro hp
    let _ : Fact n.Prime := ⟨hp⟩
    exact prime_congruence hn

end OMA.R_OeisA108866_conjecture_R2
