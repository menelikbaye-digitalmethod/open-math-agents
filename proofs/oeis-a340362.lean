import OMAStatements.S_oeis_a340362


open Finset Polynomial

namespace A340362Screen

theorem card_of_small_multiples {s : Finset ℕ} {d p : ℕ} (hd : 0 < d)
    (hmul : ∀ n ∈ s, d ∣ n) (hbound : ∀ n ∈ s, n < p * d) : s.card ≤ p := by
  have hcard : s.card ≤ (range p).card := by
    refine card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (hbound n hn))
    · intro a ha b hb he
      have h := congrArg (fun n : ℕ => n * d) he
      rwa [Nat.div_mul_cancel (hmul a ha), Nat.div_mul_cancel (hmul b hb)] at h
  simpa using hcard

theorem grouped_card_le {s : Finset ℕ} {p : ℕ} {R : Type*} [AddCommMonoid R]
    (value : ℕ → R)
    (h : ∀ r < p, ∑ e ∈ s.filter (fun e => e % p = r), value e ≠ 0) :
    p ≤ s.card := by
  classical
  have hsub : range p ⊆ s.image (fun e => e % p) := by
    intro r hr
    have hne : (s.filter (fun e => e % p = r)).Nonempty := by
      by_contra hn
      have he := not_nonempty_iff_eq_empty.mp hn
      exact h r (mem_range.mp hr) (by simp [he])
    rcases hne with ⟨e, he⟩
    exact mem_image.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  simpa using (card_le_card hsub).trans card_image_le

theorem one_zero_merge_lt {t b : ℕ} (ht : 1 < t) (hb : 1 < b) :
    t * (b + 1) - 1 < (2 * t - 1) * b := by
  have hleft : 1 ≤ t * (b + 1) := Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
  have hright : 1 ≤ 2 * t := by omega
  zify [hleft, hright] at *
  have hh : 0 < ((t : ℤ) - 1) * ((b : ℤ) - 1) := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hb)
  nlinarith

theorem eq_scaled_cyclotomic_from_roots {p : ℕ} (hp : p.Prime) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ p) (g : ℂ[X]) (hdeg : g.natDegree < p)
    (hzero : ∀ i : ℕ, 0 < i → i < p → g.eval (ξ ^ i) = 0) :
    g = C (g.eval 1 / (p : ℂ)) * cyclotomic p ℂ := by
  let : Fact p.Prime := ⟨hp⟩
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : Fin p => ξ ^ (i : ℕ))
    (fun i j h => Fin.ext (hξ.pow_inj i.isLt j.isLt h)) ?_ ?_
  · intro i
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · simp [h0, eval_one_cyclotomic_prime, hpC]
    · have hcop : (i : ℕ).Coprime p :=
        (Nat.coprime_of_lt_prime (Nat.ne_of_gt h0) i.isLt hp).symm
      rw [hzero _ h0 i.isLt, eval_mul, eval_C,
        (hξ.pow_of_coprime _ hcop).isRoot_cyclotomic hp.pos, mul_zero]
  · rw [Fintype.card_fin]
    refine max_lt hdeg ((natDegree_C_mul_le _ _).trans_lt ?_)
    simpa [natDegree_cyclotomic, Nat.totient_prime hp] using
      (Nat.sub_lt hp.pos (by decide : 0 < 1))

noncomputable def foldResidues (p : ℕ) (f : ℤ[X]) (η : ℂ) : ℂ[X] :=
  ∑ e ∈ f.support, monomial (e % p) ((f.coeff e : ℂ) * η ^ e)

theorem natDegree_foldResidues_lt {p : ℕ} (hp : 0 < p) (f : ℤ[X]) (η : ℂ) :
    (foldResidues p f η).natDegree < p := by
  unfold foldResidues
  have hle := natDegree_sum_le_of_forall_le
    (s := f.support) (n := p - 1)
    (fun e => monomial (e % p) ((f.coeff e : ℂ) * η ^ e)) (by
      intro e he
      exact (natDegree_monomial_le _).trans (by have := Nat.mod_lt e hp; omega))
  omega

theorem coeff_foldResidues (p : ℕ) (f : ℤ[X]) (η : ℂ) (r : ℕ) :
    (foldResidues p f η).coeff r =
    ∑ e ∈ f.support.filter (fun e => e % p = r), (f.coeff e : ℂ) * η ^ e := by
  rw [foldResidues, finsetSum_coeff, Finset.sum_filter]
  congr 1
  ext e
  simp [coeff_monomial, eq_comm]

theorem eval_foldResidues (p : ℕ) (f : ℤ[X]) (η ξ : ℂ) (hξ : ξ ^ p = 1) :
    (foldResidues p f η).eval ξ = f.eval₂ (Int.castRingHom ℂ) (η * ξ) := by
  rw [foldResidues, eval_finsetSum, eval₂_eq_sum, Polynomial.sum]
  refine sum_congr rfl fun e _ => ?_
  have hpow : ξ ^ (e % p) = ξ ^ e := by
    conv_rhs => rw [← Nat.mod_add_div e p]
    rw [pow_add, pow_mul, hξ, one_pow, mul_one]
  simp [hpow, mul_pow, mul_assoc]

theorem grouped_single {s : Finset ℕ} {p : ℕ} (hp : 0 < p) (hcard : s.card ≤ p)
    {R : Type*} [AddCommMonoid R] (value : ℕ → R) (c : R) (hc : c ≠ 0)
    (h : ∀ r < p, ∑ e ∈ s.filter (fun e => e % p = r), value e = c) :
    ∀ e ∈ s, value e = c := by
  classical
  have himage : (s.image (fun e => e % p)).card = s.card := by
    have hsub : range p ⊆ s.image (fun e => e % p) := by
      intro r hr
      by_contra hnone
      have hempty : s.filter (fun e => e % p = r) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hnone (mem_image.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
      exact hc ((h r (mem_range.mp hr)).symm.trans (by simp [hempty]))
    exact le_antisymm card_image_le (hcard.trans (by simpa using card_le_card hsub))
  have hinj := card_image_iff.mp himage
  intro e he
  have hf : s.filter (fun x => x % p = e % p) = {e} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hxe⟩
      exact hinj hx he hxe
    · rintro rfl
      exact ⟨he, rfl⟩
  simpa [hf] using h (e % p) (Nat.mod_lt e hp)

theorem cyclotomic_fold_constant {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : m.Coprime p) {η : ℂ} (hη : IsPrimitiveRoot η m) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ r < p,
      ∑ e ∈ (cyclotomic (m * p) ℤ).support.filter (fun e => e % p = r),
        ((cyclotomic (m * p) ℤ).coeff e : ℂ) * η ^ e = c := by
  let : Fact p.Prime := ⟨hp⟩
  let f := cyclotomic (m * p) ℤ
  let g := foldResidues p f η
  let ξ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hξ : IsPrimitiveRoot ξ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have heval (w : ℂ) (hw : w ^ p = 1) :
      g.eval w = (cyclotomic (m * p) ℂ).eval (η * w) := by
    rw [show g = foldResidues p f η from rfl, eval_foldResidues _ _ _ _ hw]
    rw [show f = cyclotomic (m * p) ℤ from rfl, ← eval_map, map_cyclotomic_int]
  have hzero (i : ℕ) (hi : 0 < i) (hip : i < p) : g.eval (ξ ^ i) = 0 := by
    have hiξ := hξ.pow_of_coprime i (Nat.coprime_of_lt_prime hi.ne' hip hp).symm
    rw [heval _ hiξ.pow_eq_one]
    have ho := (Commute.all η (ξ ^ i)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rwa [← hη.eq_orderOf, ← hiξ.eq_orderOf])
    rw [← hη.eq_orderOf, ← hiξ.eq_orderOf] at ho
    exact (ho ▸ IsPrimitiveRoot.orderOf (η * ξ ^ i)).isRoot_cyclotomic (Nat.mul_pos hm hp.pos)
  have hone : g.eval 1 ≠ 0 := by
    rw [heval _ (one_pow _), mul_one]
    intro h
    have hr := (isRoot_cyclotomic_iff_charZero (Nat.mul_pos hm hp.pos)).mp h
    have he := hη.unique hr
    have hj : m < m * p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    omega
  let c : ℂ := g.eval 1 / p
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨c, div_ne_zero hone hpC, fun r hr => ?_⟩
  change (∑ e ∈ f.support.filter (fun e => e % p = r), (f.coeff e : ℂ) * η ^ e) = c
  rw [← coeff_foldResidues, ← show g = foldResidues p f η from rfl,
    eq_scaled_cyclotomic_from_roots hp hξ g (natDegree_foldResidues_lt hp.pos f η) hzero,
    coeff_C_mul]
  have hc : (cyclotomic p ℂ).coeff r = 1 := by
    rw [cyclotomic_prime, finsetSum_coeff]
    simp [coeff_X_pow, mem_range.mpr hr]
  rw [hc, mul_one]

theorem strict_cyclotomic_support {p m d : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : m.Coprime p) (hd : 0 < d) (hdt : m.totient < d)
    (hdvd : ∀ e : ℕ, m ∣ e * 2 → d ∣ e) :
    p < (cyclotomic (m * p) ℤ).support.card := by
  by_contra hsize
  push Not at hsize
  let f := cyclotomic (m * p) ℤ
  let η := Complex.exp (2 * Real.pi * Complex.I / m)
  have hη : IsPrimitiveRoot η m := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨c, hc, hgroups⟩ := cyclotomic_fold_constant hp hm hpm hη
  have hcval := grouped_single hp.pos hsize (fun e => (f.coeff e : ℂ) * η ^ e) c hc hgroups
  have hconst : f.coeff 0 = 1 := by
    apply cyclotomic_coeff_zero
    exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hm)
  have hz : 0 ∈ f.support := mem_support_iff.mpr (by simp [hconst])
  have hcone : c = 1 := by simpa [hconst, eq_comm] using hcval 0 hz
  have hn : ∀ e ∈ f.support, d ∣ e := by
    intro e he
    have hval := hcval e he
    rw [hcone] at hval
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hval
    rw [norm_mul, norm_pow, hη.norm'_eq_one hm.ne', one_pow, mul_one,
      Complex.norm_intCast, norm_one] at hnorm
    have habs : |f.coeff e| = 1 := by exact_mod_cast hnorm
    have hs : (f.coeff e)^2 = 1 := by
      rw [← sq_abs, habs, one_pow]
    have hsC : (f.coeff e : ℂ)^2 = 1 := by exact_mod_cast hs
    apply hdvd e
    apply hη.dvd_of_pow_eq_one
    have hsq := congrArg (fun a : ℂ => a ^ 2) hval
    rw [mul_pow, hsC, one_mul, one_pow, ← pow_mul] at hsq
    exact hsq
  have hlow : p ≤ f.support.card :=
    grouped_card_le (fun e => (f.coeff e : ℂ) * η ^ e) (fun r hr => by
      rw [hgroups r hr]; exact hc)
  have hdeg : f.natDegree = (p - 1) * m.totient := by
    change (cyclotomic (m * p) ℤ).natDegree = _
    rw [natDegree_cyclotomic, Nat.totient_mul hpm, Nat.totient_prime hp, Nat.mul_comm]
  have hlimit : ∀ e ∈ f.support, e < (p - 1) * d := by
    intro e he
    calc
      e ≤ f.natDegree := le_natDegree_of_mem_supp _ he
      _ = (p - 1) * m.totient := hdeg
      _ < (p - 1) * d := Nat.mul_lt_mul_of_pos_left hdt (by have := hp.two_le; omega)
  have hupper : f.support.card ≤ p - 1 := card_of_small_multiples hd hn hlimit
  have hp2 := hp.two_le
  omega

theorem strict_support_of_odd_part {p k v : ℕ} (hp : p.Prime) (hv : Odd v)
    (hv1 : 1 < v) (hpm : (2 ^ k * v).Coprime p) :
    p < (cyclotomic ((2 ^ k * v) * p) ℤ).support.card := by
  have hvpos : 0 < v := by omega
  have hvc : v.Coprime 2 := by
    apply Nat.Coprime.symm
    apply (Nat.coprime_or_dvd_of_prime Nat.prime_two v).resolve_right
    rcases hv with ⟨a, ha⟩
    rintro ⟨b, hb⟩
    omega
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at hpm ⊢
    apply strict_cyclotomic_support hp hvpos hpm hvpos (Nat.totient_lt _ hv1)
    intro e he
    exact (hvc.dvd_mul_right).mp he
  | succ k =>
    have hpow : 0 < 2 ^ k := by positivity
    have hoddTot := Nat.totient_lt _ hv1
    have htot' : (2 ^ (k + 1) * v).totient < 2 ^ k * v := by
      rw [Nat.totient_mul ((hvc.pow_right (k + 1)).symm),
        Nat.totient_prime_pow_succ Nat.prime_two]
      simpa using Nat.mul_lt_mul_of_pos_left hoddTot hpow
    apply strict_cyclotomic_support hp (by positivity) hpm (by positivity) htot'
    intro e he
    apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2)
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using he

theorem card_support_expand {k : ℕ} (hk : 0 < k) (f : ℤ[X]) :
    (expand ℤ k f).support.card = f.support.card := by
  have he : (expand ℤ k f).support = f.support.image (fun n => k * n) := by
    ext e
    rw [mem_support_iff, coeff_expand hk, mem_image]
    by_cases hd : k ∣ e
    · rw [if_pos hd]
      constructor
      · intro hc
        exact ⟨e / k, mem_support_iff.mpr hc, Nat.mul_div_cancel' hd⟩
      · rintro ⟨n, hn, rfl⟩
        simpa [Nat.mul_div_cancel_left _ hk] using mem_support_iff.mp hn
    · rw [if_neg hd]
      simp only [ne_eq, not_true_eq_false, false_iff]
      rintro ⟨n, hn, rfl⟩
      exact hd (dvd_mul_right _ _)
  rw [he]
  exact card_image_iff.mpr (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h)

theorem card_support_cyclotomic_reduce {p m : ℕ} (hp : p.Prime) (j : ℕ) :
    (cyclotomic (m * p ^ (j + 1)) ℤ).support.card = (cyclotomic (m * p) ℤ).support.card := by
  induction j with
  | zero => simp
  | succ j hj =>
    have hd : p ∣ m * p ^ (j + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact dvd_mul_left _ _
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hp hd ℤ,
      card_support_expand hp.pos, hj]

theorem card_support_cyclotomic_of_totient_one {p m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hpm : m.Coprime p) (ht : m.totient = 1) :
    (cyclotomic (m * p) ℤ).support.card = p := by
  let η := Complex.exp (2 * Real.pi * Complex.I / m)
  have hη : IsPrimitiveRoot η m := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨c, hc, hgroups⟩ := cyclotomic_fold_constant hp hm hpm hη
  have hlow : p ≤ (cyclotomic (m * p) ℤ).support.card :=
    grouped_card_le (fun e => ((cyclotomic (m * p) ℤ).coeff e : ℂ) * η ^ e) (fun r hr => by
      rw [hgroups r hr]; exact hc)
  apply le_antisymm _ hlow
  have hdeg : (cyclotomic (m * p) ℤ).natDegree = p - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_mul hpm, Nat.totient_prime hp, ht, one_mul]
  have hsub : (cyclotomic (m * p) ℤ).support ⊆ range p := by
    intro e he
    have h := le_natDegree_of_mem_supp _ he
    rw [hdeg] at h
    exact mem_range.mpr (by have := hp.pos; omega)
  simpa using card_le_card hsub

theorem card_support_cyclotomic_classification {p m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hpm : m.Coprime p) (j : ℕ) :
    (cyclotomic (m * p ^ (j + 1)) ℤ).support.card = p ↔ ∃ k : ℕ, m = 2 ^ k := by
  rw [card_support_cyclotomic_reduce hp j]
  constructor
  · intro he
    obtain ⟨k, v, hv, hkv⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    have hvpos : 0 < v := by
      rcases hv with ⟨t, ht⟩
      omega
    have hv1 : v = 1 := by
      by_contra h
      have hs := strict_support_of_odd_part hp hv (show 1 < v by omega)
        (show (2 ^ k * v).Coprime p by rwa [← hkv])
      rw [← hkv, he] at hs
      omega
    exact ⟨k, by simpa [hv1] using hkv⟩
  · rintro ⟨k, rfl⟩
    cases k with
    | zero =>
      exact card_support_cyclotomic_of_totient_one hp (by decide) hpm (by decide)
    | succ k =>
      rw [mul_comm, card_support_cyclotomic_reduce Nat.prime_two k, mul_comm]
      have hc : (2 : ℕ).Coprime p := hpm.coprime_dvd_left (dvd_pow_self _ (by omega))
      exact card_support_cyclotomic_of_totient_one hp (by decide) hc (by decide)

end A340362Screen



open Finset

namespace A340362Screen

def zeroCount (n i : ℕ) : ℕ :=
  ((range i).filter (fun j => n.testBit j = false)).card

noncomputable def encodeFrom (k n : ℕ) : ℕ :=
  ∏ i ∈ range n.size, if n.testBit i then Nat.nth Nat.Prime (k + zeroCount n i) else 1

theorem encodeFrom_zero (k : ℕ) : encodeFrom k 0 = 1 := by
  simp [encodeFrom]

theorem zeroCount_bit (b : Bool) (n i : ℕ) :
    zeroCount (Nat.bit b n) (i + 1) = (if b then 0 else 1) + zeroCount n i := by
  have hsum (m j : ℕ) :
      zeroCount m j = ∑ t ∈ range j, if m.testBit t = false then 1 else 0 := by
    simpa only [zeroCount, Nat.cast_id] using
      (Finset.natCast_card_filter (R := ℕ) (fun t => m.testBit t = false) (range j))
  rw [hsum, sum_range_succ', hsum n i]
  simp only [Nat.testBit_bit_zero, Nat.testBit_bit_succ]
  cases b <;> simp [Nat.add_comm]

theorem encodeFrom_bit (b : Bool) (k n : ℕ) :
    encodeFrom k (Nat.bit b n) =
      if b then Nat.nth Nat.Prime k * encodeFrom k n else encodeFrom (k + 1) n := by
  by_cases h : Nat.bit b n = 0
  · have hfalse : b = false := by
      have hb := Nat.testBit_bit_zero b n
      rw [h] at hb
      simpa using hb.symm
    subst b
    have hn : n = 0 := by simpa [Nat.bit_false] using h
    subst n
    simp [encodeFrom_zero]
  unfold encodeFrom
  rw [Nat.size_bit h, prod_range_succ']
  cases b
  · simp only [Nat.testBit_bit_zero, Bool.false_eq_true, if_false, mul_one, Nat.testBit_bit_succ]
    refine prod_congr rfl (fun i hi => ?_)
    rw [zeroCount_bit]
    simp [Nat.add_assoc]
  · simp only [Nat.testBit_bit_zero, if_true, Nat.testBit_bit_succ,
      show zeroCount (Nat.bit true n) 0 = 0 by
        simp only [zeroCount, range_zero, filter_empty, card_empty], Nat.add_zero]
    rw [mul_comm]
    congr 1
    refine prod_congr rfl (fun i hi => ?_)
    rw [zeroCount_bit]
    simp

theorem encodeFrom_mul₂ (k n : ℕ) :
    encodeFrom k (2 * n + 1) = Nat.nth Nat.Prime k * encodeFrom k n := by
  simpa [Nat.bit_val] using encodeFrom_bit true k n

theorem encodeFrom_mul₂_no_one (k n : ℕ) :
    encodeFrom k (2 * n) = encodeFrom (k + 1) n := by
  simpa [Nat.bit_val] using encodeFrom_bit false k n


end A340362Screen

namespace A340362Screen

/-- Merge bits from the low end. Retain each one and synchronize successive zeros. -/
def binaryMerge (u v : ℕ) : ℕ :=
  if u = 0 then v
  else if v = 0 then u
  else if u % 2 = 1 then 2 * binaryMerge (u / 2) v + 1
  else if v % 2 = 1 then 2 * binaryMerge u (v / 2) + 1
  else 2 * binaryMerge (u / 2) (v / 2)
termination_by u + v
decreasing_by all_goals omega

theorem binaryMerge_bound (u v : ℕ) :
    1 + binaryMerge u v ≤ (u + 1) * (v + 1) := by
  rw [binaryMerge]
  by_cases hu : u = 0
  · simp [hu, Nat.add_comm]
  rw [if_neg hu]
  by_cases hv : v = 0
  · simp [hv, Nat.add_comm]
  rw [if_neg hv]
  by_cases huo : u % 2 = 1
  · rw [if_pos huo]
    have hrec := binaryMerge_bound (u / 2) v
    have he : u + 1 = 2 * (u / 2 + 1) := by omega
    rw [he, Nat.mul_assoc]
    omega
  rw [if_neg huo]
  by_cases hvo : v % 2 = 1
  · rw [if_pos hvo]
    have hrec := binaryMerge_bound u (v / 2)
    have he : v + 1 = 2 * (v / 2 + 1) := by omega
    rw [he, Nat.mul_left_comm]
    omega
  rw [if_neg hvo]
  have hrec := binaryMerge_bound (u / 2) (v / 2)
  have heu : u = 2 * (u / 2) := by omega
  have hev : v = 2 * (v / 2) := by omega
  calc
    1 + 2 * binaryMerge (u / 2) (v / 2)
        ≤ 2 * ((u / 2 + 1) * (v / 2 + 1)) - 1 := by omega
    _ ≤ (u + 1) * (v + 1) := by
      rw [show (u + 1) * (v + 1) = (2 * (u / 2) + 1) * (2 * (v / 2) + 1) by
        exact congrArg₂ (fun a b : ℕ => (a + 1) * (b + 1)) heu hev]
      calc
        2 * ((u / 2 + 1) * (v / 2 + 1)) - 1
            ≤ 2 * ((u / 2 + 1) * (v / 2 + 1)) := Nat.sub_le _ _
        _ ≤ (2 * (u / 2) + 1) * (2 * (v / 2) + 1) := by
          have hh : 1 ≤ (u / 2) * (v / 2) :=
            Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
          nlinarith only [hh]
termination_by u + v
decreasing_by all_goals omega

theorem binaryMerge_strict {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hue : u % 2 = 0) (hve : v % 2 = 0) :
    1 + binaryMerge u v < (u + 1) * (v + 1) := by
  have hrec := binaryMerge_bound (u / 2) (v / 2)
  have heu : u = 2 * (u / 2) := by omega
  have hev : v = 2 * (v / 2) := by omega
  rw [binaryMerge]
  simp only [hu.ne', hv.ne', hue, hve, Nat.zero_ne_one, if_false]
  calc
    1 + 2 * binaryMerge (u / 2) (v / 2)
        < 2 * ((u / 2 + 1) * (v / 2 + 1)) := by omega
    _ ≤ (u + 1) * (v + 1) := by
      rw [show (u + 1) * (v + 1) = (2 * (u / 2) + 1) * (2 * (v / 2) + 1) by
        exact congrArg₂ (fun a b : ℕ => (a + 1) * (b + 1)) heu hev]
      have hh : 1 ≤ (u / 2) * (v / 2) := Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
      nlinarith only [hh]


end A340362Screen
namespace A340362Screen

theorem encodeFrom_even (k u : ℕ) (hu : u % 2 = 0) :
    encodeFrom k u = encodeFrom (k + 1) (u / 2) := by
  conv_lhs => rw [show u = 2 * (u / 2) by omega]
  exact encodeFrom_mul₂_no_one _ _

theorem encodeFrom_odd (k u : ℕ) (hu : u % 2 = 1) :
    encodeFrom k u = Nat.nth Nat.Prime k * encodeFrom k (u / 2) := by
  conv_lhs => rw [show u = 2 * (u / 2) + 1 by omega]
  exact encodeFrom_mul₂ _ _

theorem encodeFrom_merge (k u v : ℕ) :
    encodeFrom k (binaryMerge u v) = encodeFrom k u * encodeFrom k v := by
  rw [binaryMerge]
  by_cases hu : u = 0
  · simp [hu, encodeFrom_zero]
  rw [if_neg hu]
  by_cases hv : v = 0
  · simp [hv, encodeFrom_zero]
  rw [if_neg hv]
  by_cases huo : u % 2 = 1
  · rw [if_pos huo, encodeFrom_mul₂, encodeFrom_merge k (u / 2) v, encodeFrom_odd k u huo]
    exact (mul_assoc _ _ _).symm
  rw [if_neg huo]
  by_cases hvo : v % 2 = 1
  · rw [if_pos hvo, encodeFrom_mul₂, encodeFrom_merge k u (v / 2), encodeFrom_odd k v hvo]
    ac_rfl
  rw [if_neg hvo, encodeFrom_mul₂_no_one, encodeFrom_merge (k + 1) (u / 2) (v / 2),
    encodeFrom_even k u (by omega), encodeFrom_even k v (by omega)]
termination_by u + v
decreasing_by all_goals omega


end A340362Screen

open Finset in
theorem A340362Screen.encodeFrom_excludes_lower {j k : ℕ} (hjk : j < k) (n : ℕ) :
    ¬ Nat.nth Nat.Prime j ∣ A340362Screen.encodeFrom k n := by
  intro h
  have hj := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  unfold A340362Screen.encodeFrom at h
  obtain ⟨i, _, hi⟩ := (hj.prime.dvd_finsetProd_iff _).mp h
  split at hi
  · have hkp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + A340362Screen.zeroCount n i)
    have he := (Nat.prime_dvd_prime_iff_eq hj hkp).mp hi
    have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (show j < k + A340362Screen.zeroCount n i by omega)
    exact hlt.ne he
  · exact hj.not_dvd_one hi

namespace A340362Screen

theorem encodeFrom_dvd_lowest (k n : ℕ) :
    Nat.nth Nat.Prime k ∣ encodeFrom k n ↔ n % 2 = 1 := by
  by_cases hn : n % 2 = 1
  · rw [encodeFrom_odd k n hn]
    exact ⟨fun _ => hn, fun _ => dvd_mul_right _ _⟩
  · have he : n % 2 = 0 := by omega
    rw [encodeFrom_even k n he]
    exact ⟨fun hd => (encodeFrom_excludes_lower (Nat.lt_succ_self k) _ hd).elim, fun h => (hn h).elim⟩

theorem encodeFrom_injective (k u v : ℕ) (h : encodeFrom k u = encodeFrom k v) : u = v := by
  by_cases hz : u + v = 0
  · omega
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hpar : (u % 2 = 1) ↔ (v % 2 = 1) := by
    rw [← encodeFrom_dvd_lowest k u, ← encodeFrom_dvd_lowest k v, h]
  by_cases hu : u % 2 = 1
  · have hv := hpar.mp hu
    rw [encodeFrom_odd k u hu, encodeFrom_odd k v hv] at h
    have ht := encodeFrom_injective k (u / 2) (v / 2) (Nat.eq_of_mul_eq_mul_left hp.pos h)
    omega
  · have hue : u % 2 = 0 := by omega
    have hve : v % 2 = 0 := by have := fun hv => hu (hpar.mpr hv); omega
    rw [encodeFrom_even k u hue, encodeFrom_even k v hve] at h
    have ht := encodeFrom_injective (k + 1) (u / 2) (v / 2) h
    omega
termination_by u + v
decreasing_by all_goals omega

end A340362Screen

namespace A340362Screen

open Finset

theorem encodeFrom_pos (k n : ℕ) : 0 < encodeFrom k n := by
  unfold encodeFrom
  apply prod_pos
  intro i _
  split
  · exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
  · decide

theorem encodeFrom_gt_one {k n : ℕ} (hn : 0 < n) : 1 < encodeFrom k n := by
  have hne : encodeFrom k n ≠ 1 := by
    intro h
    rw [← encodeFrom_zero k] at h
    exact hn.ne' (encodeFrom_injective k n 0 h)
  have := encodeFrom_pos k n
  omega

theorem binaryMerge_pos_left {u v : ℕ} (hu : 0 < u) : 0 < binaryMerge u v := by
  by_contra h
  push Not at h
  have hz : binaryMerge u v = 0 := by omega
  have hcode := encodeFrom_merge 0 u v
  rw [hz, encodeFrom_zero] at hcode
  have hu' := encodeFrom_gt_one (k := 0) hu
  have hv' := encodeFrom_pos 0 v
  have hh := Nat.le_mul_of_pos_right (encodeFrom 0 u) hv'
  omega

theorem binaryMerge_even {u v : ℕ} (hu : u % 2 = 0) (hv : v % 2 = 0) :
    (binaryMerge u v) % 2 = 0 := by
  rw [binaryMerge]
  by_cases hz : u = 0
  · simp [hz, hv]
  by_cases hw : v = 0
  · simp [hz, hw, hu]
  simp [hz, hw, hu, hv]

open Finset in
theorem encode_odd_product (s : Finset ℕ) (val : ℕ → ℕ)
    (hv : ∀ i ∈ s, 0 < val i ∧ val i % 2 = 0) :
    ∃ m : ℕ, m % 2 = 0 ∧ (s.Nonempty → 0 < m) ∧
      encodeFrom 0 m = ∏ i ∈ s, encodeFrom 0 (val i) ∧
      1 + m ≤ ∏ i ∈ s, (val i + 1) ∧
      (1 < s.card → 1 + m < ∏ i ∈ s, (val i + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by decide, by simp, by simp [encodeFrom_zero], by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm, hmpos, henc, hbound, hstrict⟩ :=
      ih (fun i hi => hv i (mem_insert_of_mem hi))
    have hva := hv a (mem_insert_self _ _)
    refine ⟨binaryMerge (val a) m, binaryMerge_even hva.2 hm,
      fun _ => binaryMerge_pos_left hva.1, ?_, ?_, ?_⟩
    · rw [encodeFrom_merge, henc, prod_insert ha]
    · rw [prod_insert ha]
      exact (binaryMerge_bound _ _).trans (Nat.mul_le_mul_left _ (by simpa [Nat.add_comm] using hbound))
    · intro hc
      rw [card_insert_of_notMem ha] at hc
      have hn : s.Nonempty := card_pos.mp (by omega)
      rw [prod_insert ha]
      exact (binaryMerge_strict hva.1 (hmpos hn) hva.2 hm).trans_le
        (Nat.mul_le_mul_left _ (by simpa [Nat.add_comm] using hbound))

end A340362Screen
namespace A340362Screen

open Finset OMA.S_oeis_a340362

theorem D_eq_encode (n : ℕ) : D n = encodeFrom 0 (n - 1) := by
  simp [D, encodeFrom, zerosBelow, zeroCount, prod_filter]

theorem D_one : D 1 = 1 := by
  rw [D_eq_encode, show (1 : ℕ) - 1 = 0 by decide, encodeFrom_zero]

theorem D_double {n : ℕ} (hn : 0 < n) : D (2 * n) = 2 * D n := by
  rw [D_eq_encode, show 2 * n - 1 = 2 * (n - 1) + 1 by omega, encodeFrom_mul₂,
    Nat.nth_prime_zero_eq_two, ← D_eq_encode]

theorem D_two_pow_mul (k : ℕ) {n : ℕ} (hn : 0 < n) : D (2 ^ k * n) = 2 ^ k * D n := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [pow_succ', mul_assoc, D_double (by positivity), hk, ← mul_assoc]

theorem separate_two (n : ℕ) (g : ℕ → ℕ → ℕ) (hg : g 2 0 = 1) :
    n.factorization.prod g =
      g 2 (n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, g p (n.factorization p) := by
  classical
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  by_cases h : 2 ∈ n.primeFactors
  · rw [mul_comm, prod_erase_mul _ _ h]
  · have hz : n.factorization 2 = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h
      simpa using h
    rw [hz, hg, one_mul, erase_eq_of_notMem h]

theorem D_eq_T_iff_small (n : ℕ) (hn : n ≠ 0) :
    D n = T n ↔ (n.primeFactors.erase 2).card ≤ 1 := by
  let s := n.primeFactors.erase 2
  let k := n.factorization 2
  let v := fun p : ℕ => p ^ n.factorization p
  let u := ∏ p ∈ s, v p
  have hpos (p : ℕ) (hp : p ∈ s) : 1 < v p := by
    have h := (mem_erase.mp hp).2
    have hq := Nat.prime_of_mem_primeFactors h
    have he : n.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact h
    exact one_lt_pow₀ hq.one_lt he
  have hu : 0 < u := prod_pos (fun p hp => (hpos p hp).trans' (by decide))
  have hvalid : ∀ p ∈ s, 0 < v p - 1 ∧ (v p - 1) % 2 = 0 := by
    intro p hp
    have h := hpos p hp
    have hodd : Odd (v p) :=
      ((Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).odd_of_ne_two (mem_erase.mp hp).1).pow
    rcases hodd with ⟨t, ht⟩
    omega
  have hn' : n = 2 ^ k * u := by
    rw [← Nat.prod_factorization_pow_eq_self hn, separate_two n (fun p e => p ^ e) (by decide)]
  have hDn : D n = 2 ^ k * D u := by
    conv_lhs => rw [hn']
    exact D_two_pow_mul k hu
  have hTn : T n = 2 ^ k * ∏ p ∈ s, D (v p) := by
    rw [T, separate_two n (fun p e => D (p ^ e)) (by simpa using D_one)]
    change D (2 ^ k) * _ = _
    rw [← mul_one (2 ^ k), D_two_pow_mul k (by decide), D_one, mul_one]
  have hcancel : (D n = T n) ↔ D u = ∏ p ∈ s, D (v p) := by
    rw [hDn, hTn, mul_left_cancel_iff_of_pos (by positivity : 0 < 2 ^ k)]
  change (D n = T n) ↔ s.card ≤ 1
  rw [hcancel]
  constructor
  · intro heq
    by_contra hc
    push Not at hc
    obtain ⟨m, _, _, hm, _, hstrict⟩ := encode_odd_product s (fun p => v p - 1) hvalid
    have hu_eq : 1 + m = u := by
      have hcode : encodeFrom 0 m = encodeFrom 0 (u - 1) := by
        simpa only [← D_eq_encode, ← heq] using hm
      have h := encodeFrom_injective 0 m (u - 1) hcode
      omega
    have hl := hstrict hc
    have hp : (∏ p ∈ s, (v p - 1 + 1)) = u := by
      apply prod_congr rfl
      intro p hp
      have := hpos p hp
      omega
    rw [hp, hu_eq] at hl
    omega
  · intro h
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [u, hs, D_one]
    · have hc : s.card = 1 := by
        have := card_pos.mpr hs
        omega
      obtain ⟨p, hp⟩ := card_eq_one.mp hc
      simp [u, hp]

end A340362Screen
namespace A340362Screen

open Finset Polynomial OMA.S_oeis_a340362

theorem cyclotomic_eq_gpf_iff_small (n : ℕ) (hn : 1 < n) :
    (cyclotomic n ℤ).support.card = gpf n ↔ (n.primeFactors.erase 2).card ≤ 1 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := hn.ne'
  have hf : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn1
    exact ⟨p, (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hp, hd⟩⟩
  let p := n.primeFactors.sup id
  have hpMem : p ∈ n.primeFactors := by
    simpa [p] using (Finset.sup_mem_of_nonempty (f := id) hf)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpMem
  have hpDvd := Nat.dvd_of_mem_primeFactors hpMem
  obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
  have hm : 0 < m := by
    by_contra hm
    push Not at hm
    have : m = 0 := by omega
    exact hpm (this ▸ dvd_zero p)
  have he : e ≠ 0 := by
    rintro rfl
    apply hpm
    rw [hnm, pow_zero, one_mul] at hpDvd
    exact hpDvd
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e-1, by omega⟩
  have hpGpf : gpf n = p := by simp [gpf, hn1, p]
  have hc := card_support_cyclotomic_classification hp hm (hp.coprime_iff_not_dvd.mpr hpm).symm j
  rw [← show n = m * p ^ (j + 1) by simpa [mul_comm] using hnm] at hc
  rw [hpGpf, hc]
  constructor
  · rintro ⟨k, hk⟩
    have hsub : n.primeFactors.erase 2 ⊆ {p} := by
      intro q hq
      obtain ⟨hq2, hqn⟩ := mem_erase.mp hq
      obtain ⟨hqp, hqd⟩ := (Nat.mem_primeFactors_of_ne_zero hn0).mp hqn
      rw [hnm, hk] at hqd
      apply mem_singleton.mpr
      rcases hqp.dvd_mul.mp hqd with he | he
      · exact (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow he)
      · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp
          (hqp.dvd_of_dvd_pow he))).elim
    simpa using card_le_card hsub
  · intro hcard
    rcases m.eq_two_pow_or_exists_odd_prime_and_dvd with hs | ⟨q, hq, hqd, hqodd⟩
    · exact hs
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd (2 : ℕ)) hqodd
    have hqn : q ∈ n.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hq, hnm ▸ hqd.trans (dvd_mul_left _ _)⟩
    have hqle : q ≤ p := Finset.le_sup (f := id) hqn
    have hp2 : p ≠ 2 := by have := hq.two_le; omega
    have hqp : q ≠ p := by
      rintro rfl
      exact hpm hqd
    have hsub : ({q,p} : Finset ℕ) ⊆ n.primeFactors.erase 2 := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_erase.mpr ⟨hq2,hqn⟩
      · exact mem_erase.mpr ⟨hp2,hpMem⟩
    have hn := card_le_card hsub
    simp [hqp] at hn
    omega

theorem support_one_large : 2 ≤ (cyclotomic 1 ℤ).support.card := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ (cyclotomic 1 ℤ).support := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [mem_support_iff, cyclotomic_one, coeff_sub, Polynomial.coeff_one]
  simpa using card_le_card hsub

end A340362Screen

open OMA.S_oeis_a340362 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340362.main := by
  ext n
  simp only [Set.mem_ofPred_eq, InA070776]
  by_cases hn : 2 ≤ n
  · rw [and_iff_right hn, and_iff_right (show 1 ≤ n by omega), sub_eq_zero]
    norm_cast
    exact (A340362Screen.D_eq_T_iff_small n (by omega)).trans
      (A340362Screen.cyclotomic_eq_gpf_iff_small n (by omega)).symm
  · have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with rfl | rfl
    · simp
    · simp only [show ¬ (2 ≤ (1 : ℕ)) by decide, false_and,
        show (1 : ℕ) ≤ 1 by decide, true_and, gpf, if_true, false_iff]
      have := A340362Screen.support_one_large
      omega

