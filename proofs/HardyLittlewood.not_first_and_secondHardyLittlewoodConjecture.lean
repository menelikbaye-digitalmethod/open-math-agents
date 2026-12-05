import FormalConjectures.Wikipedia.HardyLittlewood

/-!
Richards' theorem (1974): the first and second Hardy–Littlewood conjectures are incompatible.
We encode Engelsma's admissible 447-tuple of diameter 3158 via its 446 half-gaps (each in `1..12`),
verify admissibility for all primes `q ≤ 447` and `π(3159) ≤ 446` in the kernel, prove positivity
of the singular series and logarithmic integral, and contradict `π(p - 1 + 3159) ≤ π(p - 1) + π(3159)`.
-/

namespace HardyLittlewood.Richards

open Asymptotics Filter
open scoped Nat.Prime

private def unpack : ℕ → ℕ → ℕ → List ℕ
  | 0, cur, _ => [cur]
  | n + 1, cur, bits => cur :: unpack n (cur + 2 * (bits % 16)) (bits / 16)

private def tuple : List ℕ :=
  unpack 446 0
    0x31651264233343323439833451243651531542373213b12165424812343275153435313245421543512345615361621245333424921324833135372121c365126784231248781542375121234215433534231983133534212615126151234333239124591332375157233133813656139231591245136533315153483721272a333633215618453315132912a2316621632126721683361323424276513321231636531243534335372343519533159162157275159121243233346513231b1531338421534213632333432151621575721234326342121632631351542121

private def trialOK (n : ℕ) : ℕ → ℕ → Bool
  | 0, k => decide (n < k * k)
  | fuel + 1, k => decide (n < k * k) || (n % k != 0 && trialOK n fuel (k + 1))

private def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && trialOK n n 2

private lemma isPrimeB_of_prime {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  have htr : ∀ fuel k, 2 ≤ k → n + 1 ≤ fuel + k → trialOK n fuel k = true := fun fuel => by
    induction fuel with
    | zero => intro k hk hfk; simp only [trialOK, decide_eq_true_eq]; nlinarith
    | succ fuel ih =>
      intro k hk hfk
      simp only [trialOK, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
      by_cases hlt : n < k * k
      · exact Or.inl hlt
      · refine Or.inr ⟨fun h0 => ?_, ih (k + 1) (by omega) (by omega)⟩
        have : k < n := by nlinarith
        rcases hn.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hn.two_le, htr n 2 le_rfl (by omega)⟩

private theorem tuple_length : tuple.length = 447 := by decide +kernel
private theorem tuple_chain : tuple.IsChain (· < ·) := by decide +kernel
private theorem tuple_even_le : tuple.all (fun x => x % 2 == 0 && decide (x ≤ 3158)) = true := by decide +kernel
private theorem tuple_adm :
    (List.range' 2 446).all (fun q => !isPrimeB q || (List.range q).any fun r => tuple.all fun x => x % q != r) = true := by
  decide +kernel
private theorem count_isPrimeB : Nat.count (fun n => isPrimeB n = true) 3160 = 446 := by decide +kernel

private def m : Fin (Nat.succ 446) → ℕ := fun i => tuple.get (Fin.cast tuple_length.symm i)

private theorem m_01 : m 0 = 0 ∧ m 1 = 2 := by decide +kernel

private lemma tuple_nodup : tuple.Nodup := (List.isChain_iff_pairwise.mp tuple_chain).imp ne_of_lt

private lemma m_even_le (i : Fin (Nat.succ 446)) : m i % 2 = 0 ∧ m i ≤ 3158 := by
  simpa using List.all_eq_true.mp tuple_even_le (m i) (List.get_mem _ _)

private lemma m_inj : Function.Injective m := fun _ _ h =>
  Fin.cast_injective _ ((List.nodup_iff_injective_get.mp tuple_nodup) h)

private lemma numResidues_lt (q : ℕ) (hq : q.Prime) : Nat.numResidues q m < q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  unfold Nat.numResidues
  rcases le_or_gt q 447 with hle | hgt
  · have hq' := List.all_eq_true.mp tuple_adm q (List.mem_range'_1.mpr ⟨hq.two_le, by omega⟩)
    simp only [isPrimeB_of_prime hq, Bool.not_true, Bool.false_or, List.any_eq_true,
      List.mem_range, List.all_eq_true, bne_iff_ne, ne_eq] at hq'
    obtain ⟨r, hr, hmiss⟩ := hq'
    have hne : Set.range (fun i => (m i : ZMod q)) ≠ Set.univ := fun h => by
      obtain ⟨i, hi⟩ := (Set.eq_univ_iff_forall.mp h) (r : ZMod q)
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hi
      rw [Nat.mod_eq_of_lt hr] at this
      exact hmiss (m i) (List.get_mem _ _) this
    exact (Set.ncard_lt_card hne).trans_eq (Nat.card_zmod q)
  · calc _ ≤ (Set.univ : Set (Fin (Nat.succ 446))).ncard := by
          rw [← Set.image_univ]; exact Set.ncard_image_le (Set.toFinite _)
      _ = 447 := by simp
      _ < q := hgt

private lemma numResidues_eq (q : ℕ) (hq : 3158 < q) : Nat.numResidues q m = 447 := by
  unfold Nat.numResidues
  have hinj : Function.Injective (fun i => (m i : ZMod q)) := fun i j h => by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [Nat.mod_eq_of_lt (by have := (m_even_le i).2; omega),
      Nat.mod_eq_of_lt (by have := (m_even_le j).2; omega)] at this
    exact m_inj this
  simpa using Set.ncard_range_of_injective hinj

private lemma exp_bound (n : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (hnx : (n : ℝ) * x ≤ 1 / 2) :
    |(1 - n * x) / (1 - x) ^ n - 1| ≤ 2 * (n : ℝ) ^ 2 * x ^ 2 := by
  set P : ℝ := (1 - x) ^ n
  have hlow : 1 - n * x ≤ P := by
    have := one_add_mul_le_pow (a := -x) (by linarith) n
    rw [← sub_eq_add_neg] at this; dsimp [P]; linarith
  have hup : P ≤ 1 - n * x + (n * x) ^ 2 := by
    have h1 : P ≤ Real.exp (-(n * x)) := by
      rw [show Real.exp (-(n * x)) = Real.exp (-x) ^ n by rw [← Real.exp_nat_mul]; congr 1; ring]
      exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) n
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -(n * x))
      (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith))).2
    rw [neg_sq] at h2; linarith
  have hP0 : 0 < P := by linarith
  rw [div_sub_one hP0.ne', abs_div, abs_of_pos hP0, div_le_iff₀ hP0, abs_of_nonpos (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) * x)) (by linarith : (0 : ℝ) ≤ 2 * P - 1)]

private lemma tprod_pos :
    0 < ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ Nat.succ 446 := by
  set f : { q : ℕ // q.Prime ∧ 3 ≤ q} → ℝ :=
    fun q => (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ Nat.succ 446
  have hpos : ∀ q, 0 < f q := fun q => by
    have hq3 : (3 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.2
    have hl : (Nat.numResidues q m : ℝ) < (q : ℕ) := by exact_mod_cast numResidues_lt q q.2.1
    exact div_pos (by rw [sub_pos, div_lt_one (by linarith)]; exact hl)
      (pow_pos (by rw [sub_pos, div_lt_one (by linarith)]; linarith) _)
  have hg : Summable fun q => f q - 1 := by
    have hs : Summable fun q : { q : ℕ // q.Prime ∧ 3 ≤ q} =>
        2 * ((447 : ℕ) : ℝ) ^ 2 * (1 / ((q : ℕ) : ℝ) ^ 2) :=
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Subtype.val_injective).mul_left _
    refine hs.of_norm_bounded_eventually (Filter.eventually_cofinite.2 <|
      ((Set.finite_Iic 3158).preimage Subtype.val_injective.injOn).subset fun q hq => ?_)
    by_contra hbig
    simp only [Set.mem_preimage, Set.mem_Iic, not_le] at hbig
    apply hq
    rw [Real.norm_eq_abs]; dsimp only [f]; rw [numResidues_eq _ hbig]
    set x : ℝ := 1 / ((q : ℕ) : ℝ)
    have hqR : (3158 : ℝ) < (q : ℕ) := by exact_mod_cast hbig
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hnx : ((447 : ℕ) : ℝ) * x ≤ 1 / 2 := by dsimp [x]; rw [mul_one_div, div_le_iff₀ (by linarith)]; norm_num; linarith
    simpa [x, div_eq_mul_inv, one_div_pow] using exp_bound 447 x hx0 hx1 hnx
  have hlog : Summable fun q => Real.log (f q) :=
    (Real.summable_log_one_add_of_summable hg).congr fun q => by rw [add_sub_cancel]
  rw [← Real.rexp_tsum_eq_tprod hpos hlog]
  exact Real.exp_pos _

theorem main : type_of% @HardyLittlewood.not_first_and_secondHardyLittlewoodConjecture := by
  classical
  intro hHL hHL2
  have h := hHL (k := 446) m rfl (fun i _ => Nat.even_iff.mpr (m_even_le i).1) m_inj
  dsimp only at h
  have hv : ∀ᶠ n : ℕ in atTop,
      (2 ^ 446 * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ Nat.succ 446) *
        (∫ x in (2 : ℝ)..n, 1 / x.log ^ Nat.succ 446) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hI : Set.uIcc (2 : ℝ) n = Set.Icc (2 : ℝ) n := Set.uIcc_of_le (show (2 : ℝ) ≤ n by linarith)
    have hint : 0 < ∫ t in (2 : ℝ)..n, 1 / t.log ^ Nat.succ 446 :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (ContinuousOn.intervalIntegrable <| ContinuousOn.div continuousOn_const
          ((Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.mpr
            (by rw [hI] at ht; linarith [ht.1] : (0 : ℝ) < t).ne').pow _)
          fun t ht => pow_ne_zero _ (Real.log_pos (by rw [hI] at ht; linarith [ht.1])).ne')
        (fun t ht => by have hlog : 0 < t.log := Real.log_pos (by linarith [ht.1]); positivity) (by linarith)
    exact (mul_pos (mul_pos (by positivity) tprod_pos) hint).ne'
  obtain ⟨n, hn1, hn2⟩ := (hv.and h.isBigO_symm.eq_zero_imp).exists
  have hcount : Nat.primeTupleCounting m n ≠ 0 := fun h0 => hn1 (hn2 (by simp [h0]))
  rw [Nat.primeTupleCounting, Nat.count_eq_card_filter_range, Finset.card_ne_zero] at hcount
  obtain ⟨p, hp'⟩ := hcount
  have hp : ∀ i, (p + m i).Prime := (Finset.mem_filter.mp hp').2.1.2.2
  have hp3 : 3 ≤ p := by
    have h0 : p.Prime := by simpa [m_01.1] using hp 0
    have h1 : (p + 2).Prime := by simpa [m_01.2] using hp 1
    have := h0.two_le
    by_contra hlt
    have hp2 : p = 2 := by omega
    subst hp2; exact absurd h1 (by norm_num)
  have h2 := hHL2 (x := p - 1) (y := 3159) (by omega) (by norm_num)
  unfold SecondHardyLittlewoodConjectureFor at h2
  have h3 : Nat.primeCounting 3159 ≤ 446 :=
    (Nat.count_mono_left fun k _ hk => isPrimeB_of_prime hk).trans count_isPrimeB.le
  generalize π 3159 = c at h2 h3
  unfold Nat.primeCounting Nat.primeCounting' at h2
  rw [show p - 1 + 3159 + 1 = p + 3159 by omega, show p - 1 + 1 = p by omega, Nat.count_add] at h2
  have hcard : 447 ≤ Nat.count (fun k => (p + k).Prime) 3159 := by
    rw [Nat.count_eq_card_filter_range]
    calc 447 = (Finset.univ : Finset (Fin (Nat.succ 446))).card := by simp
      _ = (Finset.univ.image m).card := (Finset.card_image_of_injective _ m_inj).symm
      _ ≤ _ := Finset.card_le_card fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := (m_even_le i).2; omega), hp i⟩
  omega

end HardyLittlewood.Richards

theorem OMA.solution : type_of% @HardyLittlewood.not_first_and_secondHardyLittlewoodConjecture :=
  HardyLittlewood.Richards.main
