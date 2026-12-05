import OMAStatements.S_oeis_a358201

/-!
A358201 permutes the positive integers. Scott R. Shannon introduced the
sequence and conjecture. Sudharsan Rajendiran formalized the submitted
statement. Prior desk notes by jwiedeman identified frequent prime divisors
of the divisor sums of record maxima as sufficient for coverage.
-/

/- Record358 -/
namespace A358
open OMA.S_oeis_a358201

noncomputable def seq : ℕ → ℕ
  | 0 => 1
  | k+1 => (terms k).getD 0 0

noncomputable def peak (k : ℕ) := (terms k).foldr max 0

theorem seq_next (k : ℕ) : seq (k+2) = next (terms k) := rfl
theorem peak_succ (k : ℕ) : peak (k+1) = max (seq (k+2)) (peak k) := rfl

theorem terms_rev (k : ℕ) : (terms k).reverse = (List.range (k+2)).map seq := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.reverse_cons, ih, show k+1+2 = (k+2)+1 by omega,
      List.range_succ (n := k+2), List.map_append]
    rfl

theorem canonical_eq (i : ℕ) : a (i+1) = seq i := by
  simp only [a, Nat.succ_ne_zero,if_false,terms_rev, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem mem_terms {k x : ℕ} : x ∈ terms k ↔ ∃ i < k+2, seq i = x := by
  rw [← List.mem_reverse, terms_rev]
  simp

theorem mem_le_peak {k x : ℕ} (hx : x ∈ terms k) : x ≤ peak k := by
  have aux (l : List ℕ) : x ∈ l → x ≤ l.foldr max 0 := by
    induction l with
    | nil => simp
    | cons y l ih =>
      simp only [List.mem_cons,List.foldr_cons]
      rintro (rfl|h)
      · exact le_max_left .. 
      · exact (ih h).trans (le_max_right ..)
  exact aux _ hx

theorem peak_mono : Monotone peak := monotone_nat_of_le_succ fun k => peak_succ k ▸ le_max_right ..
theorem peak_ge_two (k : ℕ) : 2 ≤ peak k := peak_mono (Nat.zero_le k)

theorem le_sigma {m : ℕ} (hm : 0 < m) : m ≤ sigma m := by
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ hm.ne')

private theorem exists_large (M : ℕ) (hm : 2 ≤ M) :
    ∃ v, M < v ∧ ¬ Nat.Coprime v (sigma M) := by
  have hσ : 1 < sigma M := (show 1 < M by omega).trans_le (le_sigma (by omega))
  refine ⟨sigma M*(M+1),?_,?_⟩
  · have := Nat.le_mul_of_pos_left (M+1) (by omega : 0 < sigma M)
    omega
  · change ¬ (sigma M*(M+1)).gcd (sigma M) = 1
    rw [Nat.gcd_eq_right (dvd_mul_right ..)]
    omega

theorem step_least (k : ℕ) : IsLeast
    {v | 0 < v ∧ v ∉ terms k ∧ ¬Nat.Coprime v (sigma (peak k))} (seq (k+2)) := by
  obtain ⟨v,hv,hd⟩ := exists_large (peak k) (peak_ge_two k)
  refine isLeast_csInf ⟨v,by omega,fun h => (Nat.not_le_of_gt hv) (mem_le_peak h),hd⟩

theorem seq_pos (i : ℕ) : 0 < seq i := by
  match i with
  | 0 => decide
  | 1 => decide
  | j+2 => exact (step_least j).1.1

private theorem seq_ne_of_lt {i j : ℕ} (h : i < j) : seq i ≠ seq j := by
  match j with
  | 0 => omega
  | 1 =>
    obtain rfl : i=0 := by omega
    decide
  | k+2 =>
    intro he
    exact (step_least k).1.2.1 (mem_terms.mpr ⟨i,h,he⟩)

theorem seq_inj : Function.Injective seq := fun i j he => by
  rcases lt_trichotomy i j with h|h|h
  · exact (seq_ne_of_lt h he).elim
  · exact h
  · exact (seq_ne_of_lt h he.symm).elim

theorem time_le_peak (k : ℕ) : k+2 ≤ peak k := by
  let s := (Finset.range (k+2)).image seq
  have sub : s ⊆ Finset.Icc 1 (peak k) := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_Icc.mpr ⟨seq_pos _,mem_le_peak (mem_terms.mpr ⟨i,Finset.mem_range.mp hi,rfl⟩)⟩
  have hc := Finset.card_le_card sub
  simpa [s,Finset.card_image_of_injective _ seq_inj,Nat.card_Icc] using hc

noncomputable def recNext (M : ℕ) := sInf {v | M < v ∧ ¬v.Coprime (sigma M)}

theorem recNext_spec {M : ℕ} (hM : 2 ≤ M) :
    IsLeast {v | M < v ∧ ¬ v.Coprime (sigma M)} (recNext M) := isLeast_csInf (exists_large M hM)

theorem recNext_le_add {M d : ℕ} (hM : 2 ≤ M) (hd : 1 < d) (hdiv : d ∣ sigma M) :
    recNext M ≤ M+d := by
  let v := d*(M/d+1)
  have hv : M < v := Nat.lt_mul_div_succ M (by omega)
  have hbound : v ≤ M+d := by
    have := Nat.mul_div_le M d
    dsimp [v]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  apply (le_trans · hbound)
  apply (recNext_spec hM).2
  refine ⟨hv,?_⟩
  intro hc
  have h := Nat.dvd_gcd (dvd_mul_right d (M/d+1)) hdiv
  change v.gcd (sigma M) = 1 at hc
  change d ∣ v.gcd (sigma M) at h
  rw [hc,Nat.dvd_one] at h
  omega

theorem recNext_le_sigma {M : ℕ} (hM : 2 ≤ M) : recNext M ≤ sigma M := by
  have hs : ({1,M} : Finset ℕ) ⊆ M.divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact Nat.one_mem_divisors.mpr (by omega)
    · obtain rfl : x=M := Finset.mem_singleton.mp h
      exact Nat.mem_divisors_self _ (by omega)
  have hbig : M < sigma M := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) hs (fun i _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega : 1 ≠ M)] at h
    change 1+M ≤ sigma M at h
    omega
  apply (recNext_spec hM).2
  refine ⟨hbig,?_⟩
  change ¬ (sigma M).gcd (sigma M) = 1
  rw [Nat.gcd_self]
  omega

noncomputable def records : ℕ → ℕ
  | 0 => 2
  | k+1 => recNext (records k)

theorem records_ge_two (k : ℕ) : 2 ≤ records k := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (recNext_spec ih).1.1.le

theorem records_strict : StrictMono records :=
  strictMono_nat_of_lt_succ fun k => (recNext_spec (records_ge_two k)).1.1

/-- The first departure from a given maximum occurs only after all eligible smaller
values have appeared. Its new value is the first eligible integer above that maximum. -/
private theorem next_record_time (k : ℕ) :
    ∃ j, k ≤ j ∧ peak j = peak k ∧ seq (j+2) = recNext (peak k) ∧
      peak (j+1) = seq (j+2) := by
  let M := peak k
  have ex : ∃ t, M < peak t := ⟨M,by have := time_le_peak M; omega⟩
  let t := Nat.find ex
  have ht : M < peak t := Nat.find_spec ex
  have hkt : k < t := by
    by_contra! h
    exact (Nat.not_le_of_gt ht) (peak_mono h)
  let j := t-1
  have hj : j < t := by dsimp [j]; omega
  have hkj : k ≤ j := by dsimp [j]; omega
  have he : peak j = M := le_antisymm (not_lt.mp (Nat.find_min ex hj)) (peak_mono hkj)
  have hs : j+1=t := by dsimp [j];omega
  have hm : M < seq (j+2) := by
    rw [← hs,peak_succ,he] at ht
    omega
  have hc := (step_least j).1.2.2
  rw [he] at hc
  have hnr := recNext_spec (peak_ge_two k)
  have hleft := hnr.2 (show seq (j+2) ∈ {v | M < v ∧ ¬v.Coprime (sigma M)} from ⟨hm,hc⟩)
  have htgt := hnr.1
  have hfree : recNext M ∉ terms j := by
    intro h
    have hw := mem_le_peak h
    rw [he] at hw
    exact (Nat.not_le_of_gt htgt.1) hw
  have hright := (step_least j).2 (show recNext M ∈ _ from
    ⟨by exact (show 0 < M by have := peak_ge_two k; change 0 < peak k;omega).trans htgt.1,
      hfree,he.symm ▸ htgt.2⟩)
  exact ⟨j,hkj,he,le_antisymm hright hleft,by rw [peak_succ,he,max_eq_left hm.le]⟩

theorem records_attained (r : ℕ) : ∃ k, peak k = records r := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | succ r ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨j,_,_,he,hj⟩ := next_record_time k
    exact ⟨j+1,hj.trans (he.trans (congrArg recNext hk))⟩

theorem covered {r x : ℕ} (hx : 0 < x) (hl : x ≤ records r) (hc : ¬x.Coprime (sigma (records r))) :
    ∃ i, seq i = x := by
  obtain ⟨k,hk⟩ := records_attained r
  obtain ⟨j,_,hj,he,_⟩ := next_record_time k
  have heq : peak j = records r := hj.trans hk
  by_cases hm : x ∈ terms j
  · obtain ⟨i,_,he'⟩ := mem_terms.mp hm
    exact ⟨i,he'⟩
  · have hh := (step_least j).2 (show x ∈ _ from ⟨hx,hm,heq.symm ▸ hc⟩)
    rw [he,hk] at hh
    exact (Nat.not_le_of_gt (recNext_spec (records_ge_two r)).1.1 (hh.trans hl)).elim

theorem permutation_of_frequent
    (h : ∀ p, p.Prime → ∀ B, ∃ k, B ≤ records k ∧ p ∣ sigma (records k)) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change 1 ≤ a (i+1)
    rw [canonical_eq]
    exact seq_pos i
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [canonical_eq,canonical_eq] at he
    exact congrArg Nat.succ (seq_inj he)
  · intro x hx
    change 1 ≤ x at hx
    by_cases h1 : x=1
    · exact ⟨1,by decide,h1.symm⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨k,hl,hσ⟩ := h p hp x
    obtain ⟨i,hi⟩ := covered hx hl (by
      intro hc
      have := Nat.dvd_gcd hd hσ
      change x.gcd (sigma (records k)) = 1 at hc
      rw [hc] at this
      exact hp.not_dvd_one this)
    exact ⟨i+1,Nat.succ_pos _,(canonical_eq i).trans hi⟩

end A358

/- Traps358 -/
namespace A358
open OMA.S_oeis_a358201

/-- A prime congruent to one modulo p contributes p equal summands in its
divisor sum at exponent p−1. -/
private theorem prime_exp_gate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : q ≡ 1 [MOD p]) :
    p ∣ sigma (q^(p-1)) := by
  have e : p-1+1=p := by have := hp.pos;omega
  have hsum : (∑ i ∈ Finset.range p, q^i) ≡ (∑ _i ∈ Finset.range p, (1:ℕ)) [MOD p] :=
    Nat.ModEq.sum fun i _ => by simpa using hm.pow i
  have hσ : sigma (q^(p-1)) = ∑ i ∈ Finset.range p, q^i := by
    rw [sigma, ← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply_prime_pow hq,e]
  rw [hσ]
  apply Nat.modEq_zero_iff_dvd.mp
  exact (by simpa using hsum : (∑ i ∈ Finset.range p, q^i) ≡ p [MOD p]).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))

private theorem exact_gate {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : q ≡ 1 [MOD p])
    (hx : x ≡ q^(p-1) [MOD q^p]) : p ∣ sigma x := by
  let b := q^(p-1)
  have ep : p-1+1=p := by have := hp.pos;omega
  have eqp : q^p = b*q := by rw [←ep,pow_succ]
  have hdiv : b ∣ x := (hx.dvd_iff (pow_dvd_pow q (by omega : p-1 ≤ p))).mpr (dvd_refl b)
  have hb : 0 < b := pow_pos hq.pos _
  have hsmall : b < q^p := by
    rw [eqp]
    exact lt_mul_of_one_lt_right hb hq.one_lt
  have hbad : ¬q^p ∣ x := by
    intro hd
    have := (hx.dvd_iff (dvd_refl _)).mp hd
    exact (Nat.not_le_of_gt hsmall) (Nat.le_of_dvd hb this)
  obtain ⟨u,rfl⟩ := hdiv
  have hcop : q.Coprime u := hq.coprime_iff_not_dvd.mpr (fun hh =>
    hbad (eqp ▸ Nat.mul_dvd_mul_left b hh))
  have hcop' : b.Coprime u := hcop.pow_left (p-1)
  have hσ : sigma (b*u) = sigma b * sigma u := hcop'.sum_divisors_mul
  rw [hσ]
  exact dvd_mul_of_dvd_left (prime_exp_gate hp hq hm) _

/-- Every interval of a fixed length contains two consecutive inputs whose
divisor sums are divisible by p. The primes congruent to one come from
the elementary cyclotomic proof of that case of Dirichlet's theorem. -/
theorem traps (p : ℕ) (hp : p.Prime) : ∃ C > 0, ∀ n, ∃ x, n ≤ x ∧ x+1 ≤ n+C ∧
    p ∣ sigma x ∧ p ∣ sigma (x+1) := by
  obtain ⟨q,hq,_,hmq⟩ := Nat.exists_prime_gt_modEq_one 1 hp.ne_zero
  obtain ⟨r,hr,hqr,hmr⟩ := Nat.exists_prime_gt_modEq_one q hp.ne_zero
  let Q := q^p
  let R := r^p
  let T := Q*R
  let a := q^(p-1)
  let b := r^(p-1)
  have ha : 0 < a := pow_pos hq.pos _
  have hb : 0 < b := pow_pos hr.pos _
  have ht : 0 < T := Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)
  have hcop : Q.Coprime R := ((Nat.coprime_primes hq hr).mpr (by omega)).pow_left p |>.pow_right p
  obtain ⟨v,hvQ,hvR⟩ := Nat.chineseRemainder hcop a (b-1)
  refine ⟨T+v+1,by omega,fun n => ?_⟩
  let x := T*(n/T+1)+v
  have hx : n ≤ x := by have := Nat.lt_mul_div_succ n ht; dsimp [x];omega
  have hu : x+1 ≤ n+(T+v+1) := by
    have := Nat.mul_div_le n T
    dsimp [x]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hv : x ≡ v [MOD T] := Nat.ModEq.modulus_mul_add
  have hxq : x ≡ a [MOD Q] := (hv.of_dvd (dvd_mul_right Q R)).trans hvQ
  have hxr : x ≡ b-1 [MOD R] := (hv.of_dvd (dvd_mul_left R Q)).trans hvR
  have hx1 : x+1 ≡ b [MOD R] := by simpa only [show b-1+1=b by omega] using hxr.add_right 1
  exact ⟨x,hx,hu,exact_gate hp hq hmq hxq,exact_gate hp hr hmr hx1⟩

end A358

/- Weights358 -/
namespace A358
open Finset

def weight (n : ℕ) : ℚ := 1 / (4 : ℚ) ^ (Nat.log 4 n)

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

theorem weight_anti : Antitone weight := by
  intro m n h
  unfold weight
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.log_mono_right h))

theorem weight_le_div {n : ℕ} (hn : 0 < n) : weight n ≤ 4 / (n : ℚ) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
  rw [pow_succ] at h
  unfold weight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul]
  have hc : (n : ℚ) ≤ 4 ^ (Nat.log 4 n) * 4 := by exact_mod_cast h.le
  linarith

theorem weight_on {t n : ℕ} (h : n ∈ Ico (4^t) (4^(t+1))) :
    weight n = 1 / (4 : ℚ)^t := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
  rw [weight, Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂]

theorem block_mass (t : ℕ) : ∑ n ∈ Ico (4^t) (4^(t+1)), weight n = 3 := by
  rw [sum_congr rfl (fun n hn => weight_on hn),sum_const, Nat.card_Ico,nsmul_eq_mul,pow_succ]
  rw [show (4^t * 4 - 4^t : ℕ) = 3*4^t by omega]
  push_cast
  field_simp

theorem total_mass (T : ℕ) : ∑ n ∈ Ico 1 (4^T), weight n = 3*(T : ℚ) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [← sum_Ico_consecutive weight (m := 1) (n := 4^t) (k := 4^(t+1)) (Nat.one_le_pow _ _ (by decide)) (by rw [pow_succ]; omega),
      ih, block_mass]
    push_cast
    ring

/-- Count every covered point once on the left and at least once on the right. -/
theorem interval_mass_le (U : Finset ℕ) (s : Finset ℕ) (len : ℕ → ℕ)
    (cover : ∀ n ∈ U, ∃ m ∈ s, n ∈ Ico m (m+len m)) :
    ∑ n ∈ U, weight n ≤ ∑ m ∈ s, weight m * (len m : ℚ) := by
  classical
  let f (n m : ℕ) := if n ∈ Ico m (m+len m) then weight n else 0
  have hn (n m : ℕ) : 0 ≤ f n m := by dsimp [f]; split <;> simp [weight_nonneg]
  calc
    _ ≤ ∑ n ∈ U, ∑ m ∈ s, f n m := by
      apply sum_le_sum
      intro n h
      obtain ⟨m,hm,hc⟩ := cover n h
      calc
        weight n = f n m := (if_pos hc).symm
        _ ≤ _ := single_le_sum (f:=f n) (fun j _ => hn n j) hm
    _ = ∑ m ∈ s, ∑ n ∈ U, f n m := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro m _
      let J := Ico m (m+len m)
      calc
        ∑ n ∈ U, f n m = ∑ n ∈ U.filter (· ∈ J), weight n := by
          rw [sum_filter]
        _ ≤ ∑ n ∈ J, weight n := sum_le_sum_of_subset_of_nonneg
          (fun n h => (mem_filter.mp h).2) (fun n _ _ => weight_nonneg n)
        _ ≤ ∑ _n ∈ J, weight m := sum_le_sum fun n h => weight_anti (mem_Ico.mp h).1
        _ = _ := by simp [J,mul_comm]

/-- A uniform upper bound on the mass of sufficiently late individual blocks
gives a linear upper bound on their accumulated mass, with a fixed initial cost. -/
theorem accumulate_blocks (f : ℕ → ℚ) (hf : ∀ n, 0 ≤ f n) (b : ℚ) (hb : 0 ≤ b)
    (ev : ∃ t₀, ∀ t ≥ t₀, ∑ n ∈ Ico (4^t) (4^(t+1)), f n ≤ b) :
    ∃ D : ℚ, ∀ T : ℕ, ∑ n ∈ Ico 1 (4^T), f n ≤ b*T + D := by
  obtain ⟨t₀,ht⟩ := ev
  let D := ∑ n ∈ Ico 1 (4^t₀), f n
  refine ⟨D,?_⟩
  intro T
  induction T with
  | zero => simpa [D] using (sum_nonneg (s := Ico 1 (4^t₀)) (fun n _ => hf n))
  | succ t ih =>
    by_cases h : t₀ ≤ t
    · rw [← sum_Ico_consecutive f (m := 1) (n := 4^t) (k := 4^(t+1)) (Nat.one_le_pow _ _ (by decide)) (by rw [pow_succ]; omega)]
      have := ht t h
      push_cast
      linarith
    · have hp : 4^(t+1) ≤ 4^t₀ := Nat.pow_le_pow_right (by decide) (by omega)
      have he : (∑ n ∈ Ico 1 (4^(t+1)), f n) ≤ D :=
        sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Ico.mpr ⟨(mem_Ico.mp hn).1,
          (mem_Ico.mp hn).2.trans_le hp⟩) (fun n _ _ => hf n)
      exact he.trans (le_add_of_nonneg_left (by positivity))

end A358

/- Cover358 -/
namespace A358
open Finset OMA.S_oeis_a358201

/-- Two adjacent multiples of the target in the divisor sums have to fit
strictly inside one record jump if the record orbit avoids the target. -/
theorem record_gap_cover {p B : ℕ} (hp : p.Prime)
    (avoid : ∀ i, B ≤ records i → ¬ p ∣ sigma (records i)) :
    ∃ C N : ℕ, ∀ n ≥ N, ∃ M, 2 ≤ M ∧ M ≤ n ∧
      n < M + (recNext M - M + C) ∧ Odd (sigma M) := by
  obtain ⟨D,hD,ht⟩ := traps p hp
  refine ⟨D+1,B+D+4,?_⟩
  intro n hn
  obtain ⟨x,hlo,hhi,hx,hx'⟩ := ht (n-D)
  have hxgt : 2 < x := by omega
  have hbx : B ≤ x := by omega
  have nex (i) : records i ≠ x := by
    intro hh
    exact avoid i (hh ▸ hbx) (hh ▸ hx)
  have nex' (i) : records i ≠ x+1 := by
    intro hh
    exact avoid i (by omega) (hh ▸ hx')
  have ev : ∃ i, x ≤ records i := ⟨x,records_strict.id_le x⟩
  let k := Nat.find ev
  have hk : x ≤ records k := Nat.find_spec ev
  have hk0 : k ≠ 0 := by
    intro h
    rw [h,show records 0 = 2 by rfl] at hk
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hbefore : records j < x := lt_of_not_ge (Nat.find_min ev (by change j < k; omega))
  have hs : x+1 < records (j+1) := by
    rw [hj] at hk
    change x ≤ records (j+1) at hk
    have h₀ := nex (j+1)
    have h₁ := nex' (j+1)
    omega
  have hg : x+1 < recNext (records j) := hs
  refine ⟨records j,records_ge_two _,by omega,by omega,?_⟩
  rw [← Nat.not_even_iff_odd]
  intro he
  have hle := recNext_le_add (records_ge_two j) (by decide : 1 < 2) (even_iff_two_dvd.mp he)
  omega

noncomputable def charge (C M : ℕ) : ℚ := weight M * ((recNext M - M + C : ℕ) : ℚ)
theorem charge_nonneg (C M : ℕ) : 0 ≤ charge C M := mul_nonneg (weight_nonneg _) (by positivity)

theorem covered_mass {C N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ n ≥ N, ∃ M, 2 ≤ M ∧ M ≤ n ∧ n < M+(recNext M-M+C) ∧ P M) :
    ∃ D : ℚ, ∀ T : ℕ, 3*T ≤ D + ∑ M ∈ (Ico 1 (4^T)).filter P, charge C M := by
  classical
  refine ⟨∑ n ∈ Ico 0 N, weight n, fun T => ?_⟩
  let U := Ico 1 (4^T)
  let S := U.filter P
  have early : (∑ n ∈ U.filter (· < N), weight n) ≤ ∑ n ∈ Ico 0 N, weight n :=
    sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Ico.mpr ⟨Nat.zero_le _,(mem_filter.mp hn).2⟩)
      (fun n _ _ => weight_nonneg n)
  have late : (∑ n ∈ U.filter (fun n => ¬ n < N), weight n) ≤ ∑ M ∈ S, charge C M := by
    apply interval_mass_le
    intro n hn
    obtain ⟨hnU,hnN⟩ := mem_filter.mp hn
    obtain ⟨M,hM,hMn,hle,hp⟩ := h n (by omega)
    obtain ⟨_,hnu⟩ := mem_Ico.mp hnU
    exact ⟨M,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp⟩,mem_Ico.mpr ⟨hMn,hle⟩⟩
  calc
    _ = ∑ n ∈ U, weight n := (total_mass T).symm
    _ = _ := (sum_filter_add_sum_filter_not U (· < N) weight).symm
    _ ≤ _ := add_le_add early late

end A358

/- NonPP358 -/
namespace A358
open Finset OMA.S_oeis_a358201

private theorem geom_bound (p e : ℕ) (hp : 2 ≤ p) :
    (∑ k ∈ range (e+1), p^k) ≤ 2*p^e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h := Nat.mul_le_mul_left (p^k) hp
    rw [pow_succ]
    omega

private theorem component (M p : ℕ) (hm : M ≠ 0) (hp : p ∈ M.primeFactors) :
    ∃ d : ℕ, 1 < d ∧ d ∣ sigma M ∧ d ≤ 2*p^(M.factorization p) := by
  let e := M.factorization p
  let d := ∑ k ∈ range (e+1), p^k
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ e := (hpr.dvd_iff_one_le_factorization hm).mp (Nat.dvd_of_mem_primeFactors hp)
  have hgt : 1 < d := by
    have h := single_le_sum (f := fun k => p^k) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (show 1 < e+1 by omega))
    have hp2 := hpr.two_le
    simpa [d] using (lt_of_lt_of_le (by simpa using hpr.one_lt : 1 < p^1) h)
  refine ⟨d,hgt,?_,geom_bound p e hpr.two_le⟩
  rw [sigma, Nat.sum_divisors hm]
  exact dvd_prod_of_mem _ hp

theorem small_divisor_non_prime_power {M : ℕ} (hM : 2 ≤ M) (hn : ¬ IsPrimePow M) :
    ∃ d, 1 < d ∧ d ∣ sigma M ∧ d ≤ 2*M.sqrt := by
  obtain ⟨p,hp,q,hq,hne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hM).mp hn
  have hm : M ≠ 0 := by omega
  let P := p^(M.factorization p)
  let Q := q^(M.factorization q)
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqq := Nat.prime_of_mem_primeFactors hq
  have hd1 : P ∣ M := (hpp.pow_dvd_iff_le_factorization hm).mpr (le_refl _)
  have hd2 : Q ∣ M := (hqq.pow_dvd_iff_le_factorization hm).mpr (le_refl _)
  have hc : P.Coprime Q := ((Nat.coprime_primes hpp hqq).mpr hne).pow _ _
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (hc.mul_dvd_of_dvd_of_dvd hd1 hd2)
  rcases le_total P Q with hh|hh
  · have hs : P ≤ M.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left P hh).trans hprod)
    obtain ⟨d,h1,hd,hb⟩ := component M p hm hp
    exact ⟨d,h1,hd,hb.trans (Nat.mul_le_mul_left 2 hs)⟩
  · have hs : Q ≤ M.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_right Q hh).trans hprod)
    obtain ⟨d,h1,hd,hb⟩ := component M q hm hq
    exact ⟨d,h1,hd,hb.trans (Nat.mul_le_mul_left 2 hs)⟩

theorem small_divisor_even {M : ℕ} (hM : 2 ≤ M) (he : 2 ∣ M) (hlo : ¬4096 ∣ M) :
    ∃ d, 1 < d ∧ d ∣ sigma M ∧ d ≤ 4096 := by
  have h0 : M ≠ 0 := by omega
  have hp := (Nat.mem_primeFactors_of_ne_zero h0).mpr ⟨Nat.prime_two,he⟩
  obtain ⟨d,h1,hd,hb⟩ := component M 2 h0 hp
  refine ⟨d,h1,hd,?_⟩
  have hlt : M.factorization 2 < 12 := by
    by_contra! h
    exact hlo ((Nat.prime_two.pow_dvd_iff_le_factorization h0).mpr h)
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show M.factorization 2 ≤ 11 by omega)
  exact hb.trans (Nat.mul_le_mul_left 2 ht)

theorem root_dvd_square {z : ℕ} (h : 4096 ∣ z^2 ∨ 4096 ∣ 2*z^2) : 64 ∣ z := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp
  have hv : 2^12 ∣ 2*z^2 := h.elim (fun hd => hd.trans (dvd_mul_left _ _)) id
  have he := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 2*z^2 ≠ 0)).mp hv
  simp only [Nat.factorization_mul (by decide : 2 ≠ 0) (pow_ne_zero 2 hz),Nat.factorization_pow,
    Finsupp.add_apply, Nat.prime_two.factorization_self, Finsupp.smul_apply, smul_eq_mul] at he
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hz).mpr (by omega : 6 ≤ z.factorization 2)

end A358


namespace A358
open Finset OMA.S_oeis_a358201

abbrev SquareOrTwice (M : ℕ) : Prop := IsSquare M ∨ ∃ z : ℕ, M = 2*z^2

private theorem shape_mul {a b : ℕ} (ha : SquareOrTwice a) (hb : SquareOrTwice b) :
    SquareOrTwice (a*b) := by
  rcases ha with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases hb with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact Or.inl ⟨x*y,by ring⟩
  · exact Or.inr ⟨x*y,by ring⟩
  · exact Or.inr ⟨x*y,by ring⟩
  · exact Or.inl ⟨2*x*y,by ring⟩

theorem odd_sigma_shape {M : ℕ} (h : Odd (sigma M)) : SquareOrTwice M := by
  revert h
  induction M using Nat.recOnPrimePow with
  | zero => exact fun _ => Or.inl ⟨0,rfl⟩
  | one => exact fun _ => Or.inl ⟨1,rfl⟩
  | prime_pow_mul a p e hp hpa he ih =>
    intro h
    have hc : (p^e).Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left _
    have hm : sigma (p^e*a) = sigma (p^e)*sigma a := hc.sum_divisors_mul
    rw [hm,Nat.odd_mul] at h
    refine shape_mul ?_ (ih h.2)
    by_cases h2 : p = 2
    · subst p
      rcases Nat.even_or_odd e with ⟨k,hk⟩|⟨k,hk⟩
      · exact Or.inl ⟨2^k,by rw [hk,pow_add]⟩
      · exact Or.inr ⟨2^k,by rw [hk,show 2*k+1 = (k+k)+1 by omega,pow_succ,pow_add]; ring⟩
    · have hpodd := hp.odd_of_ne_two h2
      have heven : Even e := by
        have hsum : Odd (∑ k ∈ range (e+1), p^k) := by
          rw [← ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply]
          exact h.1
        rw [Finset.odd_sum_iff_odd_card_odd] at hsum
        have hall : (range (e+1)).filter (fun k => Odd (p^k)) = range (e+1) :=
          filter_true_of_mem fun _ _ => hpodd.pow
        rw [hall,card_range] at hsum
        exact Nat.even_iff.mpr (by have := Nat.odd_iff.mp hsum; omega)
      obtain ⟨k,hk⟩ := heven
      exact Or.inl ⟨p^k,by rw [hk,pow_add]⟩

theorem shape_card {R : ℕ} {S : Finset ℕ}
    (hs : ∀ M ∈ S, M < (2*R)^2 ∧ SquareOrTwice M) : S.card ≤ 4*R := by
  let roots := range (2*R)
  let A := roots.image (fun z => z^2)
  let B := roots.image (fun z => 2*z^2)
  have hsub : S ⊆ A ∪ B := by
    intro M hm
    obtain ⟨hlt, ⟨z,hz⟩|⟨z,hz⟩⟩ := hs M hm
    · apply mem_union_left
      have zlt : z < 2*R := by by_contra! hn; nlinarith [Nat.mul_self_le_mul_self hn]
      exact mem_image.mpr ⟨z,mem_range.mpr zlt,by nlinarith⟩
    · apply mem_union_right
      have zlt : z < 2*R := by by_contra! hn; nlinarith [Nat.mul_self_le_mul_self hn]
      exact mem_image.mpr ⟨z,mem_range.mpr zlt,hz.symm⟩
  have hA : A.card ≤ 2*R := by simpa [A,roots] using (card_image_le (s:=roots) (f:=fun z => z^2))
  have hB : B.card ≤ 2*R := by simpa [B,roots] using (card_image_le (s:=roots) (f:=fun z => 2*z^2))
  have := (card_le_card hsub).trans (card_union_le A B)
  omega

theorem odd_shape_card {R : ℕ} {S : Finset ℕ}
    (hs : ∀ M ∈ S, R^2 ≤ M ∧ M < (2*R)^2 ∧ SquareOrTwice M ∧ ¬ 2 ∣ M) :
    S.card ≤ R/2 + 1 := by
  let Z := (Ico R (2*R)).filter (fun z : ℕ => ¬ 2 ∣ z)
  have hsub : S ⊆ Z.image (fun z => z^2) := by
    intro M hM
    obtain ⟨hlo,hhi,sh,hodd⟩ := hs M hM
    rcases sh with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · have hLo : R ≤ z := by by_contra! hn; nlinarith [Nat.mul_self_lt_mul_self hn]
      have hHi : z < 2*R := by by_contra! hn; nlinarith [Nat.mul_self_le_mul_self hn]
      have hz : ¬ 2 ∣ z := fun hd => hodd (dvd_mul_of_dvd_left hd z)
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_Ico.mpr ⟨hLo,hHi⟩,hz⟩,pow_two _⟩
    · exact (hodd (dvd_mul_right ..)).elim
  have hzcard : Z.card ≤ (range (R/2+1)).card := by
    apply card_le_card_of_injOn (fun z => (z-R)/2)
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hz).1
      apply mem_range.mpr
      change (z - R)/2 < R/2+1
      omega
    · intro z hz w hw he
      obtain ⟨hz1,hz2⟩ := mem_Ico.mp (mem_filter.mp hz).1
      obtain ⟨hw1,hw2⟩ := mem_Ico.mp (mem_filter.mp hw).1
      have hzo := (mem_filter.mp hz).2
      have hwo := (mem_filter.mp hw).2
      change (z-R)/2 = (w-R)/2 at he
      change ¬2 ∣ z at hzo
      change ¬2 ∣ w at hwo
      omega
  rw [card_range] at hzcard
  exact ((card_le_card hsub).trans card_image_le).trans hzcard

theorem thin_shape_card {R : ℕ} {S : Finset ℕ}
    (hs : ∀ M ∈ S, M < (2*R)^2 ∧ SquareOrTwice M ∧ 4096 ∣ M) :
    S.card ≤ 2*(2*R/64+1) := by
  let Z := range (2*R/64+1)
  let A := Z.image (fun z => (64*z)^2)
  let B := Z.image (fun z => 2*(64*z)^2)
  have hsub : S ⊆ A ∪ B := by
    intro M hm
    obtain ⟨hhi,sh,hd⟩ := hs M hm
    rcases sh with ⟨z,rfl⟩|⟨z,rfl⟩
    · have hz : 64 ∣ z := root_dvd_square (Or.inl (by simpa only [pow_two] using hd))
      obtain ⟨w,rfl⟩ := hz
      have hlt : 64*w < 2*R := by by_contra! h; nlinarith [Nat.mul_self_le_mul_self h]
      exact mem_union_left _ (mem_image.mpr ⟨w,mem_range.mpr (by omega),pow_two _⟩)
    · have hz : 64 ∣ z := root_dvd_square (Or.inr hd)
      obtain ⟨w,rfl⟩ := hz
      have hlt : 64*w < 2*R := by by_contra! h; nlinarith [Nat.mul_self_le_mul_self h]
      exact mem_union_right _ (mem_image.mpr ⟨w,mem_range.mpr (by omega),rfl⟩)
  have hA : A.card ≤ Z.card := card_image_le
  have hB : B.card ≤ Z.card := card_image_le
  have hZ : Z.card = 2*R/64 + 1 := card_range _
  have := (card_le_card hsub).trans (card_union_le A B)
  omega

theorem block_power_lower (t : ℕ) : 4^t = (2^t:ℕ)^2 := by
  rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]

theorem block_power_upper (t : ℕ) : 4^(t+1) = (2*(2^t):ℕ)^2 := by
  rw [pow_succ,block_power_lower t]
  ring

open Classical in
theorem exc_block_card (t : ℕ) :
    ((Ico (4^t) (4^(t+1))).filter SquareOrTwice).card ≤ 4*2^t := by
  apply shape_card
  intro M hM
  obtain ⟨hI,hS⟩ := mem_filter.mp hM
  exact ⟨(mem_Ico.mp hI).2.trans_eq (block_power_upper t),hS⟩

end A358


namespace A358
open Finset OMA.S_oeis_a358201

private theorem budget_sum {S : Finset ℕ} (f : ℕ → ℕ) {b : ℕ} (hf : ∀ n ∈ S, f n ≤ b) :
    ∑ n ∈ S, f n ≤ S.card*b := by
  simpa using sum_le_sum hf

private theorem nonPP_block_aux (R C : ℕ) (hR : 100000 + 20*C ≤ R) (S : Finset ℕ)
    (hs : ∀ M ∈ S, R^2 ≤ M ∧ M < (2*R)^2 ∧ ¬IsPrimePow M ∧ SquareOrTwice M) :
    2*(∑ M ∈ S, (recNext M-M+C)) ≤ 5*R^2 := by
  classical
  let E := S.filter (fun M => 2 ∣ M)
  let O := S.filter (fun M => ¬ 2 ∣ M)
  let H := E.filter (fun M => 4096 ∣ M)
  let L := E.filter (fun M => ¬ 4096 ∣ M)
  let J := fun M => recNext M - M
  have hS := shape_card (R:=R) (S:=S) (fun M hm => ⟨(hs M hm).2.1,(hs M hm).2.2.2⟩)
  have hO := odd_shape_card (R:=R) (S:=O) (fun M hm => by
    obtain ⟨hm₀,ho⟩ := mem_filter.mp hm
    obtain ⟨hl,hu,_,sh⟩ := hs M hm₀
    exact ⟨hl,hu,sh,ho⟩)
  have hH := thin_shape_card (R:=R) (S:=H) (fun M hm => by
    obtain ⟨he,hd⟩ := mem_filter.mp hm
    have hh := hs M (mem_filter.mp he).1
    exact ⟨hh.2.1,hh.2.2.2,hd⟩)
  have hL : L.card ≤ 4*R :=
    ((card_le_card (filter_subset _ _)).trans (card_le_card (filter_subset _ _))).trans hS
  have hR2 : 2 ≤ R^2 := by nlinarith
  have hbig : ∀ M ∈ S, J M ≤ 4*R := by
    intro M hm
    obtain ⟨hl,hh,hpp,_⟩ := hs M hm
    obtain ⟨d,hd,hdiv,hbound⟩ := small_divisor_non_prime_power (hR2.trans hl) hpp
    have hstep := recNext_le_add (hR2.trans hl) hd hdiv
    have hroot : M.sqrt < 2*R := Nat.sqrt_lt'.mpr hh
    dsimp [J]
    omega
  have bo := (budget_sum J (S:=O) (b:=4*R) (fun M hm => hbig M (mem_filter.mp hm).1)).trans
    (Nat.mul_le_mul_right (4*R) hO)
  have bh := (budget_sum J (S:=H) (b:=4*R) (fun M hm => hbig M (mem_filter.mp (mem_filter.mp hm).1).1)).trans
    (Nat.mul_le_mul_right (4*R) hH)
  have bl := (budget_sum J (S:=L) (b:=4096) (fun M hm => by
    obtain ⟨he,hd⟩ := mem_filter.mp hm
    obtain ⟨hsM,h2⟩ := mem_filter.mp he
    have hl := hR2.trans (hs M hsM).1
    obtain ⟨d,hpos,hdiv,hbound⟩ := small_divisor_even hl h2 hd
    have hstep := recNext_le_add hl hpos hdiv
    dsimp [J]
    omega)).trans (Nat.mul_le_mul_right 4096 hL)
  have hpart1 : (∑ M ∈ E, J M) + (∑ M ∈ O, J M) = ∑ M ∈ S, J M := by
    exact sum_filter_add_sum_filter_not _ _ _
  have hpart2 : (∑ M ∈ H, J M) + (∑ M ∈ L, J M) = ∑ M ∈ E, J M := by
    exact sum_filter_add_sum_filter_not _ _ _
  have hb : S.card*C ≤ 4*R*C := Nat.mul_le_mul_right C hS
  have hoD := Nat.mul_le_mul_right R (Nat.div_mul_le_self R 2)
  have htD := Nat.mul_le_mul_right R (Nat.div_mul_le_self (2*R) 64)
  have hlarge := Nat.mul_le_mul_right R hR
  change 2*(∑ M ∈ S, (J M + C)) ≤ _
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  nlinarith only [bo,bh,bl,hpart1,hpart2,hb,hoD,htD,hlarge]

open Classical in
theorem nonPP_block_cost (C : ℕ) : ∃ T : ℕ, ∀ t ≥ T,
    2*(∑ M ∈ (Ico (4^t) (4^(t+1))).filter (fun M => ¬ IsPrimePow M ∧ SquareOrTwice M),
      (recNext M - M + C)) ≤ 5*4^t := by
  refine ⟨100000+20*C,?_⟩
  intro t ht
  rw [block_power_lower t]
  apply nonPP_block_aux (2^t) C (ht.trans t.lt_two_pow_self.le)
  intro M hM
  obtain ⟨hI,hN,hS⟩ := mem_filter.mp hM
  exact ⟨(mem_Ico.mp hI).1, (mem_Ico.mp hI).2.trans_eq (block_power_upper t),hN,hS⟩

end A358

/- PrimeShell -/
namespace A358
open Finset

def primeShell (j : ℕ) : Finset ℕ := (Ico (2^j) (2^(j+1))).filter Nat.Prime

theorem primeLarge_card {S : Finset ℕ} {N L : ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ 2^L ≤ q ∧ q ≤ N) :
    L*S.card ≤ 2*N := by
  have sub : S ⊆ N.primesLE := fun q hq => Nat.mem_primesLE.mpr ⟨(hS q hq).2.2,(hS q hq).1⟩
  have a : (2^L)^S.card ≤ ∏ p ∈ S,p :=
    calc
      (2^L)^S.card = ∏ _p ∈ S,2^L := by simp
      _ ≤ _ := prod_le_prod' fun p hp => (hS p hp).2.1
  have b : ∏ p ∈ S,p ≤ primorial N := by
    rw [primorial_eq_prod_primesLE]
    exact prod_le_prod_of_subset_of_one_le' sub (fun x hx _ => (Nat.prime_of_mem_primesLE hx).one_lt.le)
  have c : (2:ℕ)^(L*S.card) ≤ 2^(2*N) := by
    rw [pow_mul, pow_mul (2:ℕ) 2 N]
    exact a.trans (b.trans (primorial_le_four_pow N))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp c

theorem shell_card (j : ℕ) : j*(primeShell j).card ≤ 4*2^j := by
  have h : j*(primeShell j).card ≤ 2 * 2^(j+1) := by
    apply primeLarge_card
    rintro p hp
    obtain ⟨hm,pr⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ico.mp hm
    exact ⟨pr,lo,hi.le⟩
  rw [pow_succ] at h
  omega

theorem primes_card_cut {S : Finset ℕ} {N : ℕ} (L : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) : L*S.card ≤ L*2^L + 2*N := by
  let small := S.filter (fun p => p<2^L)
  have sm : small.card ≤ 2^L := by
    calc
      _ ≤ (range (2^L)).card := card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
      _ = _ := card_range _
  have lg : L*(S\small).card ≤ 2*N := by
    apply primeLarge_card
    intro p hp
    obtain ⟨sp,ns⟩ := mem_sdiff.mp hp
    exact ⟨(hS p sp).1,le_of_not_gt fun h => ns (mem_filter.mpr ⟨sp,h⟩),(hS p sp).2⟩
  have eq := card_sdiff_add_card_eq_card (filter_subset (s:=S) (p:=fun p => p<2^L))
  change (S\small).card+small.card=S.card at eq
  rw [←eq,Nat.mul_add]
  have := Nat.mul_le_mul_left L sm
  omega

def pxExps (E : ℕ) := (Icc 1 E).filter (fun e : ℕ => (e+1).Prime)

theorem pxExps_card (E L : ℕ) : L*(pxExps E).card ≤ L*2^L+2*(E+1) := by
  let S := (pxExps E).image (fun e => e+1)
  have h : ∀ p∈S,p.Prime ∧ p ≤ E+1 := by
    rintro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨hm,pr⟩ := mem_filter.mp he
    exact ⟨pr,by have := (mem_Icc.mp hm).2;omega⟩
  have he : S.card=(pxExps E).card := card_image_of_injective _ (fun a b hh => Nat.add_right_cancel hh)
  rw [←he]
  exact primes_card_cut L h

theorem pxExps_card_trivial (E : ℕ) : (pxExps E).card ≤ E := by
  have := card_le_card (filter_subset (s:=Icc 1 E) (p:=fun e : ℕ => (e+1).Prime))
  simpa [pxExps] using this

end A358

/- PowerCosts358 -/
namespace A358
open Finset

theorem shell_weight (j : ℕ) (hj : 0 < j) :
    ∑ q ∈ primeShell j, (4:ℚ)/((q:ℚ)-1) ≤ 32/(j:ℚ) := by
  have jp : (0:ℚ) < j := by positivity
  have C := shell_card j
  have hc : (j:ℚ)*(primeShell j).card ≤ 4*(2:ℚ)^j := by exact_mod_cast C
  calc
    _ ≤ ∑ _q ∈ primeShell j, (8:ℚ)/2^j := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hm,pq⟩ := mem_filter.mp hq
      have h2 := (mem_Ico.mp hm).1
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast pq.two_le
      have hex : (2:ℚ)^j ≤ q := by exact_mod_cast h2
      apply (div_le_div_iff₀ (by linarith : (0:ℚ) < q-1) (by positivity)).mpr
      linarith
    _ = ((primeShell j).card:ℚ) * (8/2^j) := by simp
    _ ≤ _ := by
      rw [le_div_iff₀ jp]
      field_simp
      linarith

theorem square_sum_ioc (a n : ℕ) (ha : 0 < a) :
    ∑ k ∈ Ioc a (a+n), 1/(k:ℚ)^2 ≤ 1/(a:ℚ)-1/((a+n:ℕ):ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change ∑ k ∈ Ioc a ((a+n)+1), 1/(k:ℚ)^2 ≤ _
    rw [sum_Ioc_succ_top (show a ≤ a+n by omega)]
    let z : ℚ := a+n
    have zp : 0 < z := by dsimp [z];positivity
    have add : 1/(z+1)^2 ≤ 1/z-1/(z+1) := by
      field_simp
      linarith
    push_cast at ih ⊢
    dsimp [z] at add
    simp only [←add_assoc] at *
    linarith

theorem square_sum_subset {s : Finset ℕ} {a : ℕ} (ha : 0 < a) (hs : ∀ k∈s,a < k) :
    ∑ k ∈ s, 1/(k:ℚ)^2 ≤ 1/(a:ℚ) := by
  let n := s.sup id
  have sub : s ⊆ Ioc a (a+n) := by
    intro k hk
    have hk' : k ≤ n := Finset.le_sup (f:=id) hk
    exact mem_Ioc.mpr ⟨hs k hk,by omega⟩
  have h := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity : ∀ i ∈ Ioc a (a+n), i ∉ s → (0:ℚ)≤1/(i:ℚ)^2)
  exact le_trans h ((square_sum_ioc a n ha).trans (sub_le_self _ (by positivity)))

theorem square_sum_all {s : Finset ℕ} (hs : ∀ k∈s,0 < k) :
    ∑ k ∈ s, 1/(k:ℚ)^2 ≤ 2 := by
  have sub : s ⊆ insert 1 (s.erase 1) := by
    intro k hk
    by_cases he : k=1
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨he,hk⟩))
  have h := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity : ∀ i ∈ insert 1 (s.erase 1), i ∉ s → (0:ℚ)≤1/(i:ℚ)^2)
  have rest := square_sum_subset (a:=1) (s:=s.erase 1) (by decide) (fun k hk => by
    have p := mem_erase.mp hk
    have hp := hs k p.2
    omega)
  rw [sum_insert (show 1∉s.erase 1 by simp)] at h
  norm_num at h rest ⊢
  linarith

end A358
namespace A358
open Finset

def shellCost (T j : ℕ) : ℚ := ((pxExps (2*T/j)).card:ℚ) * (32/j)

def primeCostConst : ℚ := (2^4096+2)*32*1024

theorem shellCost_large {T j : ℕ} (hj : 0 < j) :
    shellCost T j ≤ 64*T * (1/(j:ℚ)^2) := by
  have jp : (0:ℚ) < j := by positivity
  have h : (pxExps (2*T/j)).card*j ≤ 2*T := (Nat.mul_le_mul_right j (pxExps_card_trivial _)).trans (Nat.div_mul_le_self ..)
  have hh : ((pxExps (2*T/j)).card:ℚ)*j ≤ 2*T := by exact_mod_cast h
  unfold shellCost
  field_simp
  linarith

theorem shellCost_small {T j : ℕ} (hj : 0 < j) :
    shellCost T j ≤ (2^4096+2)*32 + (T:ℚ)/32 * (1/(j:ℚ)^2) := by
  have jp : (0:ℚ) < j := by positivity
  have jone : (1:ℚ) ≤ j := by exact_mod_cast hj
  let E := 2*T/j
  have h := pxExps_card E 4096
  have h' : (4096:ℚ)*(pxExps E).card ≤ 4096*2^4096+2*((E:ℚ)+1) := by exact_mod_cast h
  have e : E*j ≤ 2*T := Nat.div_mul_le_self ..
  have e' : (E:ℚ)*j ≤ 2*T := by exact_mod_cast e
  change ((pxExps E).card:ℚ) * (32/j) ≤ _
  generalize vv : (2:ℚ)^4096 = V at h' ⊢
  have Vpos : 0 ≤ V := by rw [←vv];positivity
  have hh := mul_le_mul_of_nonneg_right h' jp.le
  calc
    _ ≤ (V+2)*32/(j:ℚ) + (T:ℚ)/32*(1/(j:ℚ)^2) := by
      field_simp
      nlinarith only [hh,e',jp]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      rw [div_le_iff₀ jp]
      exact le_mul_of_one_le_right (by positivity) jone

theorem shell_total (T : ℕ) (J : Finset ℕ) (hj : ∀ j∈J,0 < j) :
    ∑ j∈J,shellCost T j ≤ primeCostConst + (T:ℚ)/8 := by
  let lo := J.filter (·≤1024)
  let hi := J\lo
  have sub : lo ⊆ J := filter_subset .. 
  have hlo : lo.card≤1024 := by
    calc
      _ ≤ (Icc 1 1024).card := card_le_card fun j h => mem_Icc.mpr ⟨hj j (sub h),(mem_filter.mp h).2⟩
      _ = _ := by norm_num [Nat.card_Icc]
  have high : ∀ j∈hi,1024 < j := by
    intro j jh
    have a := mem_sdiff.mp jh
    by_contra! h
    exact a.2 (mem_filter.mpr ⟨a.1,h⟩)
  have sl := square_sum_all (s:=lo) (fun j h => hj j (sub h))
  have sh := square_sum_subset (s:=hi) (a:=1024) (by decide) high
  have lsum : ∑ j∈lo,shellCost T j ≤ primeCostConst + (T:ℚ)/16 := by
    calc
      _ ≤ ∑ j∈lo,((2^4096+2)*32 + (T:ℚ)/32*(1/(j:ℚ)^2)) := sum_le_sum fun j h => shellCost_small (hj j (sub h))
      _ = ((2^4096+2)*32)*lo.card + (T:ℚ)/32*(∑ j∈lo,1/(j:ℚ)^2) := by
        simp [sum_add_distrib,mul_sum,mul_comm]
      _ ≤ _ := by
        have card : (lo.card:ℚ)≤1024 := by exact_mod_cast hlo
        have c := mul_le_mul_of_nonneg_left card (show (0:ℚ)≤(2^4096+2)*32 by positivity)
        have s := mul_le_mul_of_nonneg_left sl (show (0:ℚ) ≤ T/32 by positivity)
        unfold primeCostConst
        exact add_le_add c (s.trans_eq (by ring))
  have hsum : ∑ j∈hi,shellCost T j ≤ (T:ℚ)/16 := by
    calc
      _ ≤ ∑ j∈hi,64*(T:ℚ)*(1/(j:ℚ)^2) := sum_le_sum fun j h => shellCost_large (by have := high j h;omega)
      _ = 64*(T:ℚ) * ∑ j∈hi,1/(j:ℚ)^2 := by rw [mul_sum]
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left sh (show (0:ℚ)≤64*T by positivity)
        linarith
  rw [← sum_sdiff sub]
  change (∑ j∈hi,_) + _ ≤ _
  linarith

end A358
namespace A358
open Finset

theorem prime_exponent_cost {T : ℕ} (S : Finset (ℕ×ℕ))
    (hs : ∀ a∈S,a.1.Prime ∧ 0 < a.2 ∧ (a.2+1).Prime ∧ a.1^a.2≤4^T) :
    ∑ a∈S,(4:ℚ)/((a.1:ℚ)-1) ≤ primeCostConst + (T:ℚ)/8 := by
  let J := S.image (fun a => a.1.log2)
  have pos {j} (hj : j∈J) : 0 < j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact (Nat.le_log2 (hs a ha).1.ne_zero).mpr (by simpa using (hs a ha).1.two_le)
  let fw := fun a : ℕ×ℕ => (4:ℚ)/((a.1:ℚ)-1)
  calc
    _ = ∑ j∈J, ∑ a∈S with a.1.log2=j, fw a := by
      symm
      apply sum_fiberwise_of_maps_to
      exact fun a ha => mem_image_of_mem _ ha
    _ ≤ ∑ j∈J,shellCost T j := by
      apply sum_le_sum
      intro j hj
      let E := 2*T/j
      have sub : S.filter (fun a => a.1.log2=j) ⊆ primeShell j ×ˢ pxExps E := by
        rintro ⟨q,e⟩ h
        obtain ⟨hh,hj'⟩ := mem_filter.mp h
        obtain ⟨qp,ep,esp,pow⟩ := hs (q,e) hh
        change q.log2=j at hj'
        have lo : 2^j ≤ q := hj' ▸ Nat.log2_self_le qp.ne_zero
        have hi : q < 2^(j+1) := hj' ▸ Nat.lt_log2_self
        have pair : (2:ℕ)^(j*e) ≤ 2^(2*T) := by
          rw [pow_mul, pow_mul (2:ℕ) 2 T]
          exact (Nat.pow_le_pow_left lo _).trans pow
        have fit := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pair
        apply mem_product.mpr
        refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,qp⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨ep,?_⟩,esp⟩⟩
        exact (Nat.le_div_iff_mul_le (pos hj)).mpr (by simpa [Nat.mul_comm] using fit)
      calc
        _ ≤ ∑ a∈primeShell j ×ˢ pxExps E, fw a := by
          apply sum_le_sum_of_subset_of_nonneg sub
          intro a ha _
          have qh := (mem_filter.mp (mem_product.mp ha).1).2
          have lb : (2:ℚ) ≤ a.1 := by exact_mod_cast qh.two_le
          exact div_nonneg (by norm_num) (by linarith)
        _ = ((pxExps E).card:ℚ) * ∑ q∈primeShell j,4/((q:ℚ)-1) := by
          rw [sum_product]
          simp [fw,mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (shell_weight j (pos hj)) (by positivity)
    _ ≤ _ := shell_total T J (fun _ => pos)

end A358
namespace A358
open Finset

theorem folded_geom (q : ℚ) (hq : 2 ≤ q) (n : ℕ) :
    ∑ k∈range (2*n), 1/q^(k/2+2) + 2/((q-1)*q^(n+1)) = 2/((q-1)*q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=(2*n+1)+1 by omega,sum_range_succ,sum_range_succ,
      show (2*n+1)/2=n by omega,show (2*n)/2=n by omega]
    have step : (1/q^(n+2)+1/q^(n+2)+2/((q-1)*q^(n+2))) = 2/((q-1)*q^(n+1)) := by
      have qpos : 0 < q := by linarith
      have qp : 0 < q^(n+1) := by positivity
      rw [show n+2=(n+1)+1 by omega,pow_succ]
      have hne : q-1≠0 := by linarith
      field_simp [hne]
      ring
    linarith

theorem composite_fiber {q : ℕ} (hq : 2 ≤ q) (E : Finset ℕ) (hE : ∀ e∈E,3 ≤ e) :
    ∑ e∈E, (8:ℚ)/(q:ℚ)^((e+1)/2) ≤ 16/(((q:ℚ)-1)*q) := by
  let U := E.image (fun e => e-3)
  let N := E.sup id + 1
  have inc : U ⊆ range (2*N) := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    have n : e ≤ E.sup id := Finset.le_sup (f:=id) he
    exact mem_range.mpr (by dsimp [N];omega)
  have eq : ∑ e∈E, (1:ℚ)/(q:ℚ)^((e+1)/2) = ∑ k∈U,1/(q:ℚ)^(k/2+2) := by
    dsimp [U]
    rw [sum_image (by intro a ha b hb eq;have := hE a ha;have := hE b hb;change a-3=b-3 at eq;omega)]
    apply sum_congr rfl
    intro a ha
    have eq : (a+1)/2=(a-3)/2+2 := by have := hE a ha;omega
    rw [eq]
  have sumle : ∑ e∈E, (1:ℚ)/(q:ℚ)^((e+1)/2) ≤ 2/(((q:ℚ)-1)*q) := by
    rw [eq]
    have le := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity : ∀ k∈range (2*N), k∉U → (0:ℚ)≤1/(q:ℚ)^(k/2+2))
    have qc : (2:ℚ) ≤ q := by exact_mod_cast hq
    have g := folded_geom q qc N
    have nn : (0:ℚ)≤2/(((q:ℚ)-1)*(q:ℚ)^(N+1)) := div_nonneg (by norm_num) (mul_nonneg (by linarith) (by positivity))
    linarith
  calc
    _ = 8*∑ e∈E, (1:ℚ)/(q:ℚ)^((e+1)/2) := by simp [mul_sum,div_eq_mul_inv]
    _ ≤ 8*(2/(((q:ℚ)-1)*q)) := mul_le_mul_of_nonneg_left sumle (by norm_num)
    _ = _ := by rw [←mul_div_assoc];norm_num

theorem composite_cost (S : Finset (ℕ×ℕ)) (hs : ∀ a∈S,2 ≤ a.1 ∧ 3 ≤ a.2) :
    ∑ a∈S, (8:ℚ)/(a.1:ℚ)^((a.2+1)/2) ≤ 64 := by
  let Q := S.image Prod.fst
  have q2 {q} (h : q∈Q) : 2 ≤ q := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact (hs a ha).1
  calc
    _ = ∑ q∈Q, ∑ a∈S with a.1=q, (8:ℚ)/(a.1:ℚ)^((a.2+1)/2) := by
      symm
      exact sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Prod.fst ha) _
    _ ≤ ∑ q∈Q,32*(1/(q:ℚ)^2) := by
      apply sum_le_sum
      intro q hq
      let I := S.filter fun a => a.1=q
      let E := I.image Prod.snd
      have same : ∑ a∈I, (8:ℚ)/(a.1:ℚ)^((a.2+1)/2) = ∑ e∈E,8/(q:ℚ)^((e+1)/2) := by
        dsimp [E]
        rw [sum_image (by intro a ha b hb eq;exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq)]
        apply sum_congr rfl
        intro a ha
        rw [(mem_filter.mp ha).2]
      have he : ∀ e∈E,3 ≤ e := by
        intro e he
        obtain ⟨a,ha,rfl⟩ := mem_image.mp he
        exact (hs a (mem_filter.mp ha).1).2
      have qp := q2 hq
      have qc : (2:ℚ) ≤ q := by exact_mod_cast qp
      have pos : (0:ℚ) < q-1 := by linarith
      calc
        _ = _ := same
        _ ≤ _ := composite_fiber qp E he
        _ ≤ 32*(1/(q:ℚ)^2) := by field_simp; nlinarith
    _ = 32*∑ q∈Q,1/(q:ℚ)^2 := by rw [mul_sum]
    _ ≤ _ := by have := square_sum_all (s:=Q) (fun q hq => by have := q2 hq;omega);linarith

end A358
namespace A358
open Finset OMA.S_oeis_a358201

def geo358 (q k : ℕ) := ∑ i∈range k,q^i

theorem sigma_pp {q : ℕ} (qp : q.Prime) (e : ℕ) : sigma (q^e)=geo358 q (e+1) := by
  rw [sigma, ←ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_one_apply_prime_pow qp

theorem geo_dvd {q d n : ℕ} (hdn : d∣n) : geo358 q d ∣ geo358 q n := by
  obtain ⟨t,rfl⟩ := hdn
  induction t with
  | zero => simp [geo358]
  | succ t ih =>
    simp only [Nat.mul_succ,geo358,sum_range_add]
    refine dvd_add ih ?_
    simp only [pow_add, ←mul_sum]
    exact dvd_mul_left .. 

theorem geo_le_twice (q k : ℕ) (hq : 2 ≤ q) : geo358 q (k+1) ≤ 2*q^k := by
  induction k with
  | zero => simp [geo358]
  | succ k ih =>
    change (∑ i ∈ range ((k+1)+1),q^i)≤_
    rw [sum_range_succ,pow_succ]
    change geo358 q (k+1) + q^k*q ≤ _
    nlinarith [Nat.mul_le_mul_left (q^k) hq]

theorem pp_jump_base {q e : ℕ} (hq : q.Prime) (he : 0 < e) :
    (recNext (q^e)-q^e)*(q-1) ≤ q^e := by
  have M : 2 ≤ q^e := hq.two_le.trans (Nat.le_self_pow he.ne' _)
  have hs := recNext_le_sigma M
  rw [sigma_pp hq] at hs
  have lo := (recNext_spec M).1.1
  have hsub := Nat.sub_add_cancel lo.le
  have hq1 := Nat.sub_add_cancel hq.one_le
  have eq : geo358 q (e+1)*(q-1)=q^(e+1)-1 := geom_sum_mul_of_one_le hq.one_le _
  have h0 := Nat.mul_le_mul_right (q-1) hs
  rw [← hsub] at h0
  rw [Nat.add_mul] at h0
  rw [eq, pow_succ] at h0
  have prodid : q^e*(q-1)+q^e = q^e*q := by
    calc
      _ = q^e*((q-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := by rw [hq1]
  have cap : q^e*q-1 ≤ q^e*q := Nat.sub_le .. 
  omega

theorem pp_jump_composite {q e : ℕ} (hq : q.Prime) (he : 0 < e) (hc : ¬(e+1).Prime) :
    (recNext (q^e)-q^e)*q^((e+1)/2) ≤ 2*q^e := by
  let d := (e+1).minFac
  have dp : d.Prime := Nat.minFac_prime (by omega)
  have dv : d∣e+1 := Nat.minFac_dvd _
  have dn : d≠e+1 := fun h => hc (h ▸ dp)
  obtain ⟨t,ht⟩ := dv
  have dt : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have dd := Nat.mul_le_mul_left d dt
  have de : d-1+(e+1)/2 ≤ e := by omega
  have d1 := dp.two_le
  have M : 2 ≤ q^e := hq.two_le.trans (Nat.le_self_pow he.ne' _)
  have gpos : 1 < geo358 q d := by
    have hh : range 2 ⊆ range d := range_mono d1
    have hh' : ∑ i∈range 2,q^i ≤ geo358 q d := sum_le_sum_of_subset_of_nonneg hh (by intros;omega)
    simp [sum_range_succ] at hh'
    have := hq.two_le
    omega
  have hh := recNext_le_add M gpos (by rw [sigma_pp hq]; exact geo_dvd ⟨t,ht⟩)
  have gd := geo_le_twice q (d-1) hq.two_le
  rw [Nat.sub_add_cancel dp.one_le] at gd
  have hl : recNext (q^e)-q^e≤2*q^(d-1) := by omega
  calc
    _ ≤ 2*q^(d-1)*q^((e+1)/2) := Nat.mul_le_mul_right _ hl
    _ = 2*q^(d-1+(e+1)/2) := by rw [pow_add,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq.pos de)

end A358

/- GluePower358 -/
namespace A358
open Finset

noncomputable def powerRep (M : ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ a : ℕ × ℕ, a.1.Prime ∧ 0 < a.2 ∧ a.1^a.2=M then Classical.choose h else (0,0)

theorem powerRep_spec {M : ℕ} (hs : IsPrimePow M) :
    (powerRep M).1.Prime ∧ 0 < (powerRep M).2 ∧ (powerRep M).1^(powerRep M).2 = M := by
  obtain ⟨p,e,hp,he,hm⟩ := (isPrimePow_nat_iff M).mp hs
  have h : ∃ a : ℕ × ℕ, a.1.Prime ∧ 0 < a.2 ∧ a.1^a.2=M := ⟨(p,e),hp,he,hm⟩
  rw [powerRep,dif_pos h]
  exact Classical.choose_spec h

private def pureCost (a : ℕ × ℕ) : ℚ := if (a.2+1).Prime then 4/((a.1:ℚ)-1)
  else 8/(a.1:ℚ)^((a.2+1)/2)

theorem pp_charge_le {q e : ℕ} (hq : q.Prime) (he : 0 < e) :
    weight (q^e) * ((recNext (q^e) - q^e : ℕ) : ℚ) ≤ pureCost (q,e) := by
  have hq0 := hq.pos
  have hq2 := hq.two_le
  have hqQ : (2:ℚ) ≤ q := by exact_mod_cast hq2
  have hM : 0 < q^e := pow_pos hq0 _
  have den : 0 < (q:ℚ)^e := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (weight_le_div hM) (show (0:ℚ) ≤ ((recNext (q^e)-q^e:ℕ):ℚ) by positivity)
  apply h₁.trans
  rw [Nat.cast_pow]
  let g : ℚ := ((recNext (q^e)-q^e:ℕ):ℚ)
  change 4/(q:ℚ)^e*g ≤ _
  by_cases h : (e+1).Prime
  · change _ ≤ (if (e+1).Prime then 4/((q:ℚ)-1) else _)
    rw [if_pos h,div_mul_eq_mul_div,div_le_div_iff₀ den (by linarith : 0 < (q:ℚ)-1)]
    have hn := pp_jump_base hq he
    have hcast : g*((q:ℚ)-1) ≤ (q:ℚ)^e := by
      dsimp [g]
      have H : ((recNext (q^e)-q^e:ℕ):ℚ)*((q-1:ℕ):ℚ) ≤ (q:ℚ)^e := by exact_mod_cast hn
      simpa only [Nat.cast_sub hq.one_le,Nat.cast_one] using H
    linarith only [mul_le_mul_of_nonneg_left hcast (by norm_num : (0:ℚ) ≤ 4)]
  · change _ ≤ (if (e+1).Prime then _ else 8/(q:ℚ)^((e+1)/2))
    rw [if_neg h,div_mul_eq_mul_div,div_le_div_iff₀ den (by positivity)]
    have hcast : g*(q:ℚ)^((e+1)/2) ≤ 2*(q:ℚ)^e := by
      dsimp [g]
      exact_mod_cast pp_jump_composite hq he h
    linarith only [mul_le_mul_of_nonneg_left hcast (by norm_num : (0:ℚ) ≤ 4)]

theorem all_powers_cost (T : ℕ) (S : Finset ℕ)
    (hs : ∀ M ∈ S, IsPrimePow M ∧ M ≤ 4^T) :
    ∑ M ∈ S, weight M * ((recNext M-M : ℕ):ℚ) ≤ primeCostConst + 64 + T/8 := by
  classical
  let A := S.image powerRep
  have prop {a} (ha : a ∈ A) : a.1.Prime ∧ 0 < a.2 ∧ a.1^a.2 ≤ 4^T := by
    obtain ⟨M,hM,rfl⟩ := mem_image.mp ha
    obtain ⟨h₁,h₂,h₃⟩ := powerRep_spec (hs M hM).1
    exact ⟨h₁,h₂,h₃.le.trans (hs M hM).2⟩
  have hinj : Set.InjOn powerRep S := by
    intro x hx y hy heq
    obtain ⟨_,_,h₁⟩ := powerRep_spec (hs x hx).1
    obtain ⟨_,_,h₂⟩ := powerRep_spec (hs y hy).1
    exact h₁.symm.trans ((congrArg (fun a : ℕ × ℕ => a.1^a.2) heq).trans h₂)
  let P (a : ℕ × ℕ) := (a.2+1).Prime
  have prime := prime_exponent_cost (T:=T) (A.filter P) (by
    intro a ha; obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact ⟨(prop ha).1,(prop ha).2.1,hp,(prop ha).2.2⟩)
  have comp := composite_cost (A.filter (fun a => ¬ P a)) (by
    intro a ha; obtain ⟨ha,hp⟩ := mem_filter.mp ha
    refine ⟨(prop ha).1.two_le,?_⟩
    have he := (prop ha).2.1
    by_contra! hh
    have : a.2=1 ∨ a.2=2 := by omega
    rcases this with h|h <;> exact hp (by dsimp [P]; rw [h];decide))
  calc
    _ ≤ ∑ M ∈ S, pureCost (powerRep M) := by
      apply sum_le_sum
      intro M hM
      obtain ⟨hp,he,hm⟩ := powerRep_spec (hs M hM).1
      have hh := pp_charge_le hp he
      rw [hm] at hh
      exact hh
    _ = ∑ a ∈ A, pureCost a := (sum_image hinj).symm
    _ = (∑ a ∈ A.filter P, 4/((a.1:ℚ)-1)) +
        ∑ a ∈ A.filter (fun a => ¬ P a), 8/(a.1:ℚ)^((a.2+1)/2) := by
      rw [← sum_filter_add_sum_filter_not A P pureCost]
      congr 1
      · exact sum_congr rfl fun a ha => if_pos (mem_filter.mp ha).2
      · exact sum_congr rfl fun a ha => if_neg (mem_filter.mp ha).2
    _ ≤ _ := by linarith
end A358

/- Finish358 -/
namespace A358
open Finset OMA.S_oeis_a358201

open Classical in
theorem nonpowers_total (C : ℕ) :
    ∃ D : ℚ, ∀ T : ℕ, (∑ M ∈ (Ico 1 (4^T)).filter
      (fun M => ¬ IsPrimePow M ∧ SquareOrTwice M), charge C M) ≤ (5/2:ℚ)*T + D := by
  classical
  let P (M : ℕ) := ¬ IsPrimePow M ∧ SquareOrTwice M
  let f (M : ℕ) := if P M then charge C M else 0
  have eqsum (s : Finset ℕ) : (∑ M ∈ s, f M) = ∑ M ∈ s.filter P, charge C M := by
    rw [sum_filter]
  obtain ⟨t₀,ht⟩ := nonPP_block_cost C
  have ev : ∀ t ≥ t₀, (∑ M ∈ Ico (4^t) (4^(t+1)), f M) ≤ 5/2 := by
    intro t hm
    rw [eqsum]
    let s := (Ico (4^t) (4^(t+1))).filter P
    let v (M : ℕ) := recNext M - M + C
    have H : 2*((∑ M ∈ s, v M : ℕ):ℚ) ≤ 5*(4:ℚ)^t := by exact_mod_cast ht t hm
    have e : ∑ M ∈ s, charge C M = 1/(4:ℚ)^t * ((∑ M ∈ s, v M : ℕ):ℚ) := by
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun M hM => by rw [charge,weight_on (mem_filter.mp hM).1]
    change (∑ M ∈ s, charge C M) ≤ _
    rw [e,one_div,← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨D,hD⟩ := accumulate_blocks f (fun n => by dsimp [f]; split <;> simp [charge_nonneg])
    (5/2) (by norm_num) ⟨t₀,ev⟩
  exact ⟨D,fun T => eqsum _ ▸ hD T⟩

open Classical in
theorem padding_total (C : ℕ) : ∃ D : ℚ, ∀ T : ℕ,
    (∑ M ∈ (Ico 1 (4^T)).filter SquareOrTwice, weight M * C) ≤ (1/8:ℚ)*T + D := by
  classical
  let f (M : ℕ) := if SquareOrTwice M then weight M * C else 0
  have eqsum (s : Finset ℕ) : (∑ M ∈ s, f M) = ∑ M ∈ s.filter SquareOrTwice, weight M * C := by
    rw [sum_filter]
  have ev (t : ℕ) (h : 32*C ≤ t) : (∑ n ∈ Ico (4^t) (4^(t+1)), f n) ≤ 1/8 := by
    let S := (Ico (4^t) (4^(t+1))).filter SquareOrTwice
    rw [eqsum]
    change (∑ M ∈ S, weight M * C) ≤ _
    rw [sum_congr rfl (fun M hM => congrArg (· * (C:ℚ)) (weight_on (mem_filter.mp hM).1)),
        sum_const,nsmul_eq_mul]
    have hc : (S.card:ℚ) ≤ 4*2^t := by exact_mod_cast exc_block_card t
    have hpow : (32:ℚ)*C ≤ 2^t := by exact_mod_cast h.trans t.lt_two_pow_self.le
    have he (t : ℕ) : (4:ℚ)^t = (2^t:ℚ)^2 := by
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul]; norm_num
    rw [he]
    have hmul := mul_le_mul hc hpow (by positivity) (by positivity)
    have hp : (0:ℚ) < 2^t := by positivity
    field_simp
    nlinarith only [hmul]
  obtain ⟨D,hD⟩ := accumulate_blocks f (fun n => by dsimp [f]; split <;> simp [mul_nonneg (weight_nonneg _) (Nat.cast_nonneg _)]) (1/8) (by norm_num) ⟨32*C,ev⟩
  exact ⟨D,fun T => eqsum _ ▸ hD T⟩

theorem frequent358 (p : ℕ) (hp : p.Prime) (B : ℕ) :
    ∃ k, B ≤ records k ∧ p ∣ sigma (records k) := by
  classical
  by_contra! hav
  obtain ⟨C,N,hc⟩ := record_gap_cover hp hav
  have cov (n : ℕ) (hn : N ≤ n) : ∃ M, 2 ≤ M ∧ M ≤ n ∧ n < M+(recNext M-M+C) ∧ SquareOrTwice M := by
    obtain ⟨M,hM,hMn,hb,hσ⟩ := hc n hn
    exact (show ∃ M, 2 ≤ M ∧ M ≤ n ∧ n < M+(recNext M-M+C) ∧ SquareOrTwice M from
      ⟨M,hM,hMn,hb,odd_sigma_shape hσ⟩)
  obtain ⟨D₀,h₀⟩ := covered_mass cov
  obtain ⟨D₁,h₁⟩ := nonpowers_total C
  obtain ⟨D₂,h₂⟩ := padding_total C
  obtain ⟨T,hT⟩ := exists_nat_gt (4*(D₀+D₁+D₂+primeCostConst+64))
  let U := Ico 1 (4^T)
  let E := U.filter SquareOrTwice
  let A := E.filter IsPrimePow
  have dec : (∑ M ∈ E, charge C M) = (∑ M ∈ A, charge C M) +
      ∑ M ∈ U.filter (fun M => ¬ IsPrimePow M ∧ SquareOrTwice M), charge C M := by
    rw [← sum_filter_add_sum_filter_not E IsPrimePow]
    congr 1
    apply sum_congr _ fun _ _ => rfl
    ext n
    simp [E, and_assoc, and_left_comm, and_comm]
  have pure := all_powers_cost T A (fun n hn => by
    obtain ⟨he,hp⟩ := mem_filter.mp hn
    exact ⟨hp,(mem_Ico.mp (mem_filter.mp he).1).2.le⟩)
  have pad : (∑ M ∈ A, weight M * (C:ℚ)) ≤ ∑ M ∈ E, weight M * C :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => mul_nonneg (weight_nonneg _) (by positivity))
  have splitSum : (∑ M ∈ A, charge C M) =
      (∑ M ∈ A, weight M * ((recNext M-M:ℕ):ℚ)) + ∑ M ∈ A, weight M * C := by
    simp only [charge,Nat.cast_add,mul_add,sum_add_distrib]
  have lo := h₀ T
  change 3*(T:ℚ) ≤ D₀ + ∑ M ∈ E, charge C M at lo
  rw [dec,splitSum] at lo
  have hnp := h₁ T
  change (∑ M ∈ U.filter (fun M => ¬ IsPrimePow M ∧ SquareOrTwice M), charge C M) ≤ _ at hnp
  have hpad := h₂ T
  change (∑ M ∈ E, weight M * (C:ℚ)) ≤ _ at hpad
  linarith only [lo,hnp,hpad,pad,pure,hT]

end A358

theorem OMA.solution : type_of% @OMA.S_oeis_a358201.main :=
  A358.permutation_of_frequent A358.frequent358
