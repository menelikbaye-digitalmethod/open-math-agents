import OMAStatements.S_oeis_a086538

open scoped BigOperators
open OMA.S_oeis_a086538

namespace A086538

private theorem signature_mul_pow {b p e : ℕ} (hb : b ≠ 0) (hp : p.Prime)
    (hpb : b < p) (he : e ≠ 0) :
    primeSignature (b * p ^ e) = e ::ₘ primeSignature b := by
  have hz : b.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hpb)
  have hmem : p ∉ b.factorization.support := by exact Finsupp.notMem_support_iff.mpr hz
  have hdis : Disjoint b.factorization.support (Finsupp.single p e).support := by
    simpa [Finsupp.support_single _ he] using hmem
  unfold primeSignature
  rw [Nat.factorization_mul hb (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.support_add_eq hdis, Finsupp.support_single _ he, Finset.union_comm,
    Finset.singleton_union, Finset.insert_val_of_notMem hmem, Multiset.map_cons]
  congr 1
  · simp [hz]
  · apply Multiset.map_congr rfl
    intro q hq
    have hne : q ≠ p := by
      intro h
      subst q
      exact hmem hq
    simp [Finsupp.single_eq_of_ne hne]

private theorem realize (s : Multiset ℕ) (hs : ∀ e ∈ s, 1 ≤ e) :
    ∃ b : ℕ, 0 < b ∧ primeSignature b = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by decide, by simp [primeSignature]⟩
  | cons e s ih =>
    obtain ⟨b, hb, hbs⟩ := ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
    obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b + 1)
    have he := hs e (Multiset.mem_cons_self _ _)
    exact ⟨b * p ^ e, Nat.mul_pos hb (Nat.pow_pos hp.pos), (signature_mul_pow hb.ne' hp (by omega) (by omega)).trans
      (by rw [hbs])⟩

private def eligible (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ (∀ i : Fin (n + 1), (seqPair i.val).1 ≠ m) ∧
    (∀ i : Fin (n + 1), primeSignature (partialSum n + m) ≠ primeSignature (partialSum i.val))}

private theorem eligible_nonempty (n : ℕ) : (eligible n).Nonempty := by
  let I := Finset.univ (α := Fin (n + 1))
  let E := I.sup (fun i => (primeSignature (partialSum i.val)).card) + 1
  let A := I.sup (fun i => (seqPair i.val).1)
  obtain ⟨b, hb, hbs⟩ := realize (Multiset.replicate E 1) (by intro a ha; have := Multiset.eq_of_mem_replicate ha; omega)
  obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (b + partialSum n + A + 1)
  have hp' : p > b := by omega
  have hprod : p ≤ b * p := by
    simpa using Nat.mul_le_mul_right p (show 1 ≤ b by omega)
  refine ⟨b * p - partialSum n, ?_, ?_, ?_⟩
  · omega
  · intro i
    have hi : (seqPair i.val).1 ≤ A := Finset.le_sup (f := fun i => (seqPair i.val).1) (Finset.mem_univ i)
    omega
  · intro i hi
    have hadd : partialSum n + (b * p - partialSum n) = b * p := by omega
    rw [hadd, ← pow_one p, signature_mul_pow hb.ne' hp hp' (by decide), hbs] at hi
    have hcard := congrArg Multiset.card hi
    simp only [Multiset.card_cons, Multiset.card_replicate] at hcard
    have hbound : (primeSignature (partialSum i.val)).card < E :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (primeSignature (partialSum i.val)).card)
        (Finset.mem_univ i))
    omega

private theorem step (n : ℕ) : (seqPair (n + 1)).1 = sInf (eligible n) := by
  rw [seqPair]
  rfl

private theorem sum_step (n : ℕ) :
    partialSum (n + 1) = partialSum n + (seqPair (n + 1)).1 := by
  unfold partialSum
  conv_lhs => rw [seqPair]
  rw [step]
  rfl

private theorem chosen (n : ℕ) : (seqPair (n + 1)).1 ∈ eligible n := by
  rw [step]
  exact Nat.sInf_mem (eligible_nonempty n)

private theorem sum_strict : StrictMono partialSum := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (chosen n).1
  rw [sum_step]
  omega

private theorem sum_pos (n : ℕ) : 0 < partialSum n :=
  lt_of_lt_of_le (show 0 < partialSum 0 by rw [partialSum, seqPair]; decide)
    (sum_strict.monotone (Nat.zero_le n))

private theorem sig_inj : Function.Injective (fun n => primeSignature (partialSum n)) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [sum_step]
  exact ((chosen k).2.2 ⟨i, hij⟩).symm

/-- At the first crossing of a missing value, its increment must already have been used. -/
private theorem skipped {s : Multiset ℕ} (hs : ∀ i, primeSignature (partialSum i) ≠ s)
    {x : ℕ} (hx : 1 < x) (hxs : primeSignature x = s) :
    ∃ i j, j ≤ i ∧ partialSum i < x ∧ x = partialSum i + (seqPair j).1 := by
  have hbase : partialSum 0 = 1 := by rw [partialSum, seqPair]
  have hlarge : ∃ n, x ≤ partialSum n := ⟨x, sum_strict.id_le x⟩
  let n := Nat.find hlarge
  have hn : x ≤ partialSum n := Nat.find_spec hlarge
  have hne : n ≠ 0 := by
    intro hz
    rw [hz, hbase] at hn
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hi] at hn
  have hix : partialSum i < x := by
    exact Nat.lt_of_not_ge (Nat.find_min hlarge (show i < n by omega))
  let m := x - partialSum i
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmx : partialSum i + m = x := by dsimp [m]; omega
  have hlt : m < (seqPair (i + 1)).1 := by
    have hxn : x ≠ partialSum (i + 1) := by
      intro h
      exact hs (i + 1) (h ▸ hxs)
    rw [sum_step] at hn hxn
    omega
  by_contra! h
  have hel : m ∈ eligible i := by
    refine ⟨hm, ?_, ?_⟩
    · intro j hj
      exact h i j (by exact Nat.le_of_lt_succ j.isLt) hix (by omega)
    · intro j hj
      rw [hmx, hxs] at hj
      exact hs j hj.symm
  have hle := Nat.sInf_le hel
  rw [← step] at hle
  omega


/-- Encode each positive part by a run of zero bits followed by a one bit, starting at
the least significant end. A list of weight `w` occupies at most `w` bits. -/
private def code : List ℕ → ℕ
  | [] => 0
  | a :: l => 2 ^ (a - 1) * (2 * code l + 1)

private theorem code_lt (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) : code l < 2 ^ l.sum := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := hl a (by simp)
    have hi := ih (fun b hb => hl b (by simp [hb]))
    have hh : 2 * code l + 1 < 2 ^ l.sum * 2 := by omega
    have hh' := Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos (n := a - 1) (by decide : 0 < 2))
    rw [← mul_assoc, ← pow_add 2 (a - 1) l.sum, ← pow_succ] at hh'
    have h : a - 1 + l.sum + 1 = a + l.sum := by omega
    simpa [code, h] using hh'

private theorem code_inj (l m : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hm : ∀ a ∈ m, 0 < a)
    (he : code l = code m) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons b m => simp [code] at he
  | cons a l ih =>
    cases m with
    | nil => simp [code] at he
    | cons b m =>
      change 2 ^ (a - 1) * (2 * code l + 1) = 2 ^ (b - 1) * (2 * code m + 1) at he
      have val (c k : ℕ) : (2 ^ c * (2 * k + 1)).factorization 2 = c := by
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by omega),
          add_zero]
      have h := congrArg (fun n : ℕ => n.factorization 2) he
      change (2 ^ (a - 1) * (2 * code l + 1)).factorization 2 =
        (2 ^ (b - 1) * (2 * code m + 1)).factorization 2 at h
      rw [val, val] at h
      have ha := hl a (by simp)
      have hb := hm b (by simp)
      have hab : a = b := by omega
      subst b
      have hc : code l = code m := by
        have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := a - 1) (by decide : 0 < 2)) he
        omega
      rw [ih m (fun d hd => hl d (by simp [hd])) (fun d hd => hm d (by simp [hd])) hc]

private def small (k n : ℕ) := n.factorization.support.filter (· < 2 ^ k)
private def large (k n : ℕ) := n.factorization.support.filter (2 ^ k ≤ ·)
private def tailSig (k n : ℕ) : Multiset ℕ := (large k n).val.map n.factorization

private theorem weight_bound {n l k : ℕ} (hn : 0 < n) (h : n ≤ 2 ^ l)
    (S : Finset ℕ) (hS : S ⊆ n.factorization.support) (hK : ∀ p ∈ S, 2 ^ k ≤ p) :
    k * (∑ p ∈ S, n.factorization p) ≤ l := by
  have hh : 2 ^ (k * ∑ p ∈ S, n.factorization p) ≤ n := by
    rw [pow_mul, ← Finset.prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ S, p ^ n.factorization p :=
        Finset.prod_le_prod' (fun p hp => Nat.pow_le_pow_left (hK p hp) _)
      _ ≤ ∏ p ∈ n.factorization.support, p ^ n.factorization p :=
        Finset.prod_le_prod_of_subset_of_one_le' hS (fun p hp _ =>
          Nat.one_le_pow _ _ (Nat.Prime.pos (Nat.prime_of_mem_primeFactors (by simpa using hp))))
      _ = n := Nat.prod_factorization_pow_eq_self hn.ne'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hh.trans h)

private theorem exp_bound {n l : ℕ} (hn : 0 < n) (h : n ≤ 2 ^ l) (p : ℕ) :
    n.factorization p ≤ l := by
  by_cases hp : p ∈ n.factorization.support
  · simpa using weight_bound hn h {p} (Finset.singleton_subset_iff.mpr hp)
      (k := 1) (fun q hq => by
        have : q = p := Finset.mem_singleton.mp hq
        subst q
        exact (Nat.prime_of_mem_primeFactors (by simpa using hp)).two_le)
  · rw [Finsupp.notMem_support_iff.mp hp]
    exact Nat.zero_le _

private theorem tail_pos {k n : ℕ} {a : ℕ} (ha : a ∈ tailSig k n) : 0 < a := by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hp).1)

private theorem tail_bound {k t n : ℕ} (hk : 0 < k) (hn : 0 < n) (h : n ≤ 2 ^ (k * t)) :
    (tailSig k n).sum ≤ t := by
  have hh := weight_bound hn h (large k n) (Finset.filter_subset _ _)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  exact Nat.le_of_mul_le_mul_left hh hk

private theorem sig_eq_of_parts {k n m : ℕ}
    (hsmall : ∀ p < 2 ^ k, n.factorization p = m.factorization p)
    (hlarge : tailSig k n = tailSig k m) : primeSignature n = primeSignature m := by
  have split (x : ℕ) : primeSignature x =
      (small k x).val.map x.factorization + tailSig k x := by
    unfold primeSignature tailSig small large
    rw [← Multiset.map_add]
    congr 1
    simp only [Finset.filter_val, ← not_lt]
    exact (Multiset.filter_add_not (· < 2 ^ k) _).symm
  rw [split n, split m, hlarge]
  have hf : small k n = small k m := by
    ext p
    simp only [small, Finset.mem_filter, Finsupp.mem_support_iff]
    constructor <;> rintro ⟨h, hp⟩
    · exact ⟨by rwa [← hsmall p hp], hp⟩
    · exact ⟨by rwa [hsmall p hp], hp⟩
  congr 1
  apply Multiset.map_congr (congrArg Finset.val hf)
  intro p hp
  exact hsmall p ((Finset.mem_filter (s := m.factorization.support) (p := (· < 2 ^ k))).mp hp).2

/-- Below `2^(k*t)`, the exponents of primes below `2^k` are each at most `k*t`.
The remaining exponents have total weight at most `t`. -/
private theorem count_steps {k t N : ℕ} (hk : 0 < k)
    (hN : ∀ i : Fin N, partialSum i ≤ 2 ^ (k * t)) :
    N ≤ (k * t + 1) ^ (2 ^ k) * 2 ^ t := by
  let f (i : Fin N) : (Fin (2 ^ k) → Fin (k * t + 1)) × Fin (2 ^ t) :=
    (fun p => ⟨(partialSum i).factorization p, Nat.lt_succ_of_le (exp_bound (sum_pos i) (hN i) p)⟩,
      ⟨code ((tailSig k (partialSum i)).sort (· ≤ ·)),
        (code_lt _ (fun _ h => tail_pos ((Multiset.mem_sort (r := (· ≤ ·))).mp h))).trans_le
          (Nat.pow_le_pow_right (by decide) (by
            rw [← Multiset.sum_coe, Multiset.sort_eq]
            exact tail_bound hk (sum_pos i) (hN i)))⟩)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply sig_inj
    apply sig_eq_of_parts (k := k)
    · intro p hp
      exact congrArg (fun z => (z.1 ⟨p, hp⟩).val) hij
    · have hcode := congrArg (fun z => z.2.val) hij
      have hsort := code_inj _ _
        (fun _ h => tail_pos ((Multiset.mem_sort (r := (· ≤ ·))).mp h))
        (fun _ h => tail_pos ((Multiset.mem_sort (r := (· ≤ ·))).mp h)) hcode
      simpa only [Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) hsort
  simpa using Fintype.card_le_of_injective f hf


open Filter in
private theorem eventually_poly_lt (c d : ℕ) :
    ∀ᶠ t : ℕ in atTop, c * t ^ d < 2 ^ t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
  have h' := (h.const_mul (c : ℝ))
  simp only [mul_zero] at h'
  filter_upwards [h'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht' : (c : ℝ) * (t : ℝ) ^ d < 2 ^ t := by
    rw [← mul_div_assoc, div_lt_one (by positivity)] at ht
    exact ht
  exact_mod_cast ht'

private theorem many_primes {t : ℕ} (ht : 1 ≤ t) (h : 12 * t ≤ 2 ^ t) :
    2 ^ (3 * t) ≤ Nat.primeCounting (2 ^ (4 * t)) := by
  let x : ℕ := 2 ^ (4 * t)
  let y : ℕ := 2 ^ (3 * t)
  have hy : 1 ≤ y := Nat.one_le_pow _ _ (by decide)
  have hx : x = y * 2 ^ t := by
    dsimp [x, y]
    rw [← pow_add]
    congr 1
    omega
  have hxy : (4 * t) * (y + 2) ≤ x := by
    rw [hx]
    calc
      _ ≤ (12 * t) * y := by nlinarith
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right y h
  have hlog : Real.log (x : ℝ) = (4 * (t : ℝ)) * Real.log 2 := by
    simp [x, Real.log_pow]
  have hlog' : Real.log ((x : ℝ) + 1) ≤ (4 * (t : ℝ) + 1) * Real.log 2 := by
    have hxpos : (1 : ℝ) ≤ x := by
      have hxnat : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
      exact_mod_cast hxnat
    calc
      _ ≤ Real.log (2 * (x : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), hlog]; ring
  have hpi := Chebyshev.pi_ge x
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [div_le_iff₀ (show 0 < Real.log (x : ℝ) by rw [hlog]; positivity)] at hpi
  have hxR : 4 * (t : ℝ) * ((y : ℝ) + 2) ≤ x := by exact_mod_cast hxy
  have hlin : (x : ℝ) - (4 * (t : ℝ) + 1) ≤ (x.primeCounting : ℝ) * (4 * (t : ℝ)) := by
    by_contra! hn
    rw [hlog] at hpi
    have hh := mul_lt_mul_of_pos_right hn hpos
    linarith [show (x.primeCounting : ℝ) * (4 * (t : ℝ)) * Real.log 2 =
      (x.primeCounting : ℝ) * (4 * (t : ℝ) * Real.log 2) by ring]
  change y ≤ x.primeCounting
  by_contra! hn
  have hnR : (x.primeCounting : ℝ) + 1 ≤ y := by
    exact_mod_cast (Nat.succ_le_of_lt hn)
  nlinarith [mul_le_mul_of_nonneg_left hnR (show 0 ≤ 4 * (t : ℝ) by positivity)]

/-- Each prime above `b` yields a distinct value with the missing signature. Each such
value below the cutoff is determined by the two indices in `skipped`. -/
private theorem bound_missing (s : Multiset ℕ) (hs : ∀ i, primeSignature (partialSum i) ≠ s)
    {k t b e : ℕ} (hk : 0 < k) (hb : 0 < b) (he : 0 < e)
    (hbS : e ::ₘ primeSignature b = s) (hbt : b ≤ 2 ^ t) (hke : 4 * e + 1 ≤ k) :
    Nat.primeCounting (2 ^ (4 * t)) ≤ ((k * t + 1) ^ (2 ^ k) * 2 ^ t) ^ 2 + (b + 1) := by
  let L : ℕ := 2 ^ (k * t)
  let P := (2 ^ (4 * t)).primesLE
  let Q := P.filter (b < ·)
  have hx (p : ℕ) (hp : p ∈ Q) : b * p ^ e ≤ L := by
    have hp' := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
    calc
      _ ≤ 2 ^ t * (2 ^ (4 * t)) ^ e := Nat.mul_le_mul hbt (Nat.pow_le_pow_left hp' _)
      _ ≤ L := by
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have hh := Nat.mul_le_mul_right t hke
        nlinarith
  have hNex : ∃ n, L < partialSum n := ⟨L + 1, lt_of_lt_of_le (Nat.lt_succ_self L) (sum_strict.id_le (L + 1))⟩
  let N := Nat.find hNex
  have hN : L < partialSum N := Nat.find_spec hNex
  have hcount := count_steps (k := k) (t := t) hk (N := N) (fun i =>
    Nat.le_of_not_gt (Nat.find_min hNex i.isLt))
  let pairs : Finset (Fin N × Fin N) := Finset.univ
  let targets := pairs.image (fun ij => partialSum ij.1 + (seqPair ij.2).1)
  have hsub : Q.image (fun p => b * p ^ e) ⊆ targets := by
    intro x h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hpP, hpB⟩ := Finset.mem_filter.mp hp
    have hprime := (Nat.mem_primesLE.mp hpP).2
    have hx' : 1 < b * p ^ e :=
      one_lt_mul_of_le_of_lt (by omega) (one_lt_pow₀ hprime.one_lt he.ne')
    obtain ⟨i, j, hji, hi, hij⟩ := skipped hs hx'
      ((signature_mul_pow hb.ne' hprime hpB he.ne').trans hbS)
    have hiN : i < N := by
      by_contra! hni
      exact (hN.trans_le (sum_strict.monotone hni)).not_ge (hi.le.trans (hx p hp))
    exact Finset.mem_image.mpr ⟨(⟨i, hiN⟩, ⟨j, hji.trans_lt hiN⟩), Finset.mem_univ _, hij.symm⟩
  have hQ : Q.card ≤ ((k * t + 1) ^ (2 ^ k) * 2 ^ t) ^ 2 := by
    have hmono : StrictMono (fun p : ℕ => b * p ^ e) := by
      intro p q hpq
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq he.ne') hb
    have hinj := hmono.injective
    rw [← Finset.card_image_of_injective Q hinj]
    apply (Finset.card_le_card hsub).trans
    apply Finset.card_image_le.trans
    simpa [pairs, pow_two] using Nat.mul_le_mul hcount hcount
  have hrest : (P.filter (fun p => ¬ b < p)).card ≤ b + 1 := by
    have hsubset : P.filter (fun p => ¬ b < p) ⊆ Finset.range (b + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2))
    simpa using Finset.card_le_card hsubset
  rw [← Nat.primesLE_card_eq_primeCounting]
  change P.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := P) (p := (b < ·))]
  exact Nat.add_le_add hQ hrest


open Filter in
private theorem all_signatures (s : Multiset ℕ) (hs : ∀ e ∈ s, 1 ≤ e) :
    ∃ n, primeSignature (partialSum n) = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by rw [partialSum, seqPair]; simp [primeSignature]⟩
  | cons e s _ =>
    by_contra! hmissing
    obtain ⟨b, hb, hbS⟩ := realize s (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
    have he : 0 < e := hs e (Multiset.mem_cons_self _ _)
    let k := 4 * e + 1
    let d := 2 ^ k * 2
    have hk : 0 < k := Nat.succ_pos _
    have hev : ∀ᶠ t : ℕ in atTop, 12 * t < 2 ^ t := by
      simpa using eventually_poly_lt 12 1
    obtain ⟨t, ht, ht₁, ht₂⟩ :
        ∃ t, b + 1 ≤ t ∧ 12 * t < 2 ^ t ∧ 2 * (k + 1) ^ d * t ^ d < 2 ^ t := by
      exact ((eventually_ge_atTop (b + 1)).and (hev.and
        (eventually_poly_lt (2 * (k + 1) ^ d) d))).exists
    have htpos : 1 ≤ t := by omega
    have hbpow : b + 1 ≤ 2 ^ t := ht.trans (Nat.lt_two_pow_self).le
    have hup := bound_missing _ hmissing hk hb he (by rw [hbS])
      ((Nat.le_succ b).trans hbpow) (le_refl k)
    have hlo := many_primes htpos ht₁.le
    have hpoly : 2 * (k * t + 1) ^ d < 2 ^ t := by
      have hle : k * t + 1 ≤ (k + 1) * t := by
        rw [show (k + 1) * t = k * t + t by ring]
        exact Nat.add_le_add_left htpos _
      apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle d))
      rwa [mul_pow, ← mul_assoc]
    have hsq : 2 * ((k * t + 1) ^ (2 ^ k) * 2 ^ t) ^ 2 < 2 ^ (3 * t) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
      change 2 * (k * t + 1) ^ d * 2 ^ (t * 2) < 2 ^ (3 * t)
      have hh := Nat.mul_lt_mul_of_pos_right hpoly (Nat.pow_pos (by decide : 0 < 2) (n := t * 2))
      rw [← pow_add, show t + t * 2 = 3 * t by omega] at hh
      exact hh
    have hb' : 2 * (b + 1) ≤ 2 ^ (3 * t) := by
      apply (Nat.mul_le_mul_left 2 hbpow).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

end A086538

theorem OMA.solution : type_of% @OMA.S_oeis_a086538.main :=
  A086538.all_signatures
