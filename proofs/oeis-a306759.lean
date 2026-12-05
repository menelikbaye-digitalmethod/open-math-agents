import OMAStatements.S_oeis_a306759

-- The repunit reduction and classification adapt the team proof of A119598.
namespace OMA.S_oeis_a306759_aux

open OMA.S_oeis_a306759

private theorem ofDigits_replicate (b d k : ℕ) :
    Nat.ofDigits b (List.replicate k d) = d * repunit b k := by
  unfold repunit
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∑ i ∈ Finset.range k, b ^ (i + 1) = b * ∑ i ∈ Finset.range k, b ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => pow_succ' b i)
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ', pow_zero, h]
    ring

private theorem repunit_of_brazilian {p b : ℕ} (hp : p.Prime)
    (h : IsBrazilianInBase p b) : ∃ m, 2 < m ∧ p = repunit b m := by
  obtain ⟨hb, hbp, hall⟩ := h
  have hne : Nat.digits b p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
  let k := (Nat.digits b p).length
  have hrep : Nat.digits b p = List.replicate k d :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx => hall x hx d hd⟩
  have hdb := Nat.digits_lt_base hb hd
  have hval : d * repunit b k = p := by
    rw [← ofDigits_replicate, ← hrep, Nat.ofDigits_digits]
  have hd1 : d = 1 := by
    rcases hp.eq_one_or_self_of_dvd d ⟨_, hval.symm⟩ with h1 | h1
    · exact h1
    · omega
  rw [hd1, one_mul] at hval
  refine ⟨k, ?_, hval.symm⟩
  by_contra! hk
  have hp2 := hp.two_le
  interval_cases k <;> simp [repunit, Finset.sum_range_succ] at hval <;> omega

private theorem classification_of_ordered_bases (hG : GoormaghtighConjecture)
    {p x y : ℕ} (hp : p.Prime) (hyx : y < x)
    (hx : IsBrazilianInBase p x) (hy : IsBrazilianInBase p y) : p = 31 ∨ p = 8191 := by
  obtain ⟨m, hm, hpm⟩ := repunit_of_brazilian hp hx
  obtain ⟨n, hn, hpn⟩ := repunit_of_brazilian hp hy
  rcases hG x y m n hy.1 hyx hm hn (hpm.symm.trans hpn) with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl (hpm.trans (by decide))
  · exact Or.inr (hpm.trans (by decide))

private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime8191 : Nat.Prime 8191 := by norm_num

private theorem digits31Base5 : Nat.digits 5 31 = List.replicate 3 1 := by decide
private theorem digits31Base2 : Nat.digits 2 31 = List.replicate 5 1 := by decide
private theorem digits8191Base90 : Nat.digits 90 8191 = List.replicate 3 1 := by decide
private theorem digits8191Base2 : Nat.digits 2 8191 = List.replicate 13 1 := by decide

private theorem brazilian_of_digits {p b k : ℕ} (hb : 1 < b) (hp : b + 1 < p)
    (hd : Nat.digits b p = List.replicate k 1) : IsBrazilianInBase p b := by
  refine ⟨hb, hp, fun i hi j hj => ?_⟩
  rw [hd, List.mem_replicate] at hi hj
  exact hi.2.trans hj.2.symm

private theorem classification (hG : GoormaghtighConjecture) (p : ℕ) :
    (p.Prime ∧ IsTwiceBrazilian p) ↔ p = 31 ∨ p = 8191 := by
  constructor
  · rintro ⟨hp, b, c, hbc, hb, hc⟩
    rcases Nat.lt_or_gt_of_ne hbc with h | h
    · exact classification_of_ordered_bases hG hp h hc hb
    · exact classification_of_ordered_bases hG hp h hb hc
  · rintro (rfl | rfl)
    · exact ⟨prime31, 2, 5, by decide,
        brazilian_of_digits (by decide) (by decide) digits31Base2,
        brazilian_of_digits (by decide) (by decide) digits31Base5⟩
    · exact ⟨prime8191, 2, 90, by decide,
        brazilian_of_digits (by decide) (by decide) digits8191Base2,
        brazilian_of_digits (by decide) (by decide) digits8191Base90⟩

-- Compare each reciprocal to the product of an inverse square and a geometric term.
private theorem summable_brazilian_reciprocals :
    Summable (fun p : {p : ℕ // IsBrazilianPrime p} => (1 : ℝ) / (p.val : ℝ)) := by
  classical
  have hex (p : {p : ℕ // IsBrazilianPrime p}) :
      ∃ b k : ℕ, 1 < b ∧ p.val = repunit b (k + 3) := by
    obtain ⟨b, m, hb, hm, hp⟩ := p.prop.2
    refine ⟨b, m - 3, hb, ?_⟩
    rwa [Nat.sub_add_cancel (show 3 ≤ m by omega)]
  choose b k hb hrep using hex
  have hinj : Function.Injective (fun p => (b p, k p)) := by
    intro p q h
    have hbase : b p = b q := congrArg Prod.fst h
    have hlength : k p = k q := congrArg Prod.snd h
    apply Subtype.ext
    rw [hrep p, hrep q, hbase, hlength]
  have hsquare : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hgeom : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hproduct := hsquare.mul_of_nonneg hgeom (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hproduct.comp_injective hinj)
  intro p
  have hpow : b p ^ (k p + 2) ≤ p.val := by
    rw [hrep p, repunit]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hpow' : (b p : ℝ) ^ (k p + 2) ≤ (p.val : ℝ) := by exact_mod_cast hpow
  have hbase : (2 : ℝ) ≤ (b p : ℝ) := by exact_mod_cast (show 2 ≤ b p from hb p)
  have hbpos : (0 : ℝ) < (b p : ℝ) := by linarith
  calc
    (1 : ℝ) / (p.val : ℝ) ≤ 1 / (b p : ℝ) ^ (k p + 2) :=
      one_div_le_one_div_of_le (pow_pos hbpos _) hpow'
    _ = (1 / (b p : ℝ) ^ 2) * (1 / (b p : ℝ)) ^ k p := by
      rw [pow_add, div_pow, one_pow, ← one_div_mul_one_div]
      exact mul_comm _ _
    _ ≤ (1 / (b p : ℝ) ^ 2) * ((1 : ℝ) / 2) ^ k p := by
      gcongr

private theorem reciprocal_nonneg (p : ℕ) : 0 ≤ reciprocalTerm p := by
  unfold reciprocalTerm
  split
  · positivity
  · exact le_rfl

private theorem summable_reciprocalTerm : Summable reciprocalTerm := by
  classical
  have hs : Summable ({p : ℕ | IsBrazilianPrime p}.indicator (fun p => (1 : ℝ) / (p : ℝ))) :=
    summable_subtype_iff_indicator.mp summable_brazilian_reciprocals
  refine hs.congr (fun p => ?_)
  by_cases hp : IsBrazilianPrime p <;> simp [reciprocalTerm, Set.indicator, hp]

private theorem count_reciprocals_once :
    brazilianPrimeConstant = 1 / 31 + 1 / 8191 +
      (∑' p : ℕ, if p = 31 ∨ p = 8191 then 0 else reciprocalTerm p) := by
  have hprime31 : IsBrazilianPrime 31 := ⟨prime31, 2, 5, by decide, by decide, by decide⟩
  have hprime8191 : IsBrazilianPrime 8191 := ⟨prime8191, 2, 13, by decide, by decide, by decide⟩
  have h31 : reciprocalTerm 31 = 1 / 31 := by simp [reciprocalTerm, hprime31]
  have h8191 : reciprocalTerm 8191 = 1 / 8191 := by simp [reciprocalTerm, hprime8191]
  have hs : Summable (fun p : ℕ => if p = 31 then 0 else reciprocalTerm p) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) summable_reciprocalTerm
    · split <;> first | exact le_rfl | exact reciprocal_nonneg p
    · split <;> first | exact le_rfl | exact reciprocal_nonneg p
  have hrest (p : ℕ) :
      (if p = 8191 then 0 else if p = 31 then 0 else reciprocalTerm p) =
        (if p = 31 ∨ p = 8191 then 0 else reciprocalTerm p) := by
    by_cases ha : p = 31 <;> by_cases hb : p = 8191 <;> simp [ha, hb]
  rw [brazilianPrimeConstant, summable_reciprocalTerm.tsum_eq_add_tsum_ite 31,
    hs.tsum_eq_add_tsum_ite 8191, tsum_congr hrest]
  simp only [show (8191 : ℕ) ≠ 31 by decide, if_false, h31, h8191, add_assoc]

end OMA.S_oeis_a306759_aux

open OMA.S_oeis_a306759_aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a306759.main := by
  exact ⟨fun hG => ⟨classification hG, digits31Base5, digits31Base2, digits8191Base90,
    digits8191Base2⟩, count_reciprocals_once⟩
