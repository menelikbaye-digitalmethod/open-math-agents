import OMAStatements.S_oeis_a240905

namespace Proof_S_oeis_a240905

open scoped BigOperators

private lemma valuation_congr {p h a b : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hb : b ≠ 0) (hmod : a ≡ b [MOD p ^ h]) (hn : ¬p ^ h ∣ a) :
    padicValNat p a = padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p a
  have he : e < h := by
    by_contra! hh
    exact hn ((padicValNat_dvd_iff_le ha).2 hh)
  have transfer {d : ℕ} (hd : d ≤ h) : p ^ d ∣ a ↔ p ^ d ∣ b := by
    have hc := hmod.of_dvd (Nat.pow_dvd_pow p hd)
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h₀ => hc.symm.trans h₀, fun h₀ => hc.trans h₀⟩
  have hlo : e ≤ padicValNat p b :=
    (padicValNat_dvd_iff_le hb).1 ((transfer he.le).1 ((padicValNat_dvd_iff_le ha).2 le_rfl))
  have hhi : ¬e + 1 ≤ padicValNat p b := by
    intro hh
    exact pow_succ_padicValNat_not_dvd ha
      ((transfer he).2 ((padicValNat_dvd_iff_le hb).2 hh))
  change e = padicValNat p b
  omega

private def factorialResidues (s : Finset ℕ) (m n : ℕ) : ↥s → ZMod m :=
  fun p => (padicValNat p.val n.factorial : ZMod m)

private def valuationResidues (s : Finset ℕ) (m n : ℕ) : ↥s → ZMod m :=
  fun p => (padicValNat p.val n : ZMod m)

private lemma factorialResidues_segment {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (m a l : ℕ) :
    factorialResidues s m (a + l) =
      factorialResidues s m a + ∑ i ∈ Finset.range l, valuationResidues s m (a + i + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
      have step : factorialResidues s m (a + l + 1) =
          factorialResidues s m (a + l) + valuationResidues s m (a + l + 1) := by
        funext p
        have : Fact (Nat.Prime p.val) := ⟨hs p.val p.property⟩
        simp only [factorialResidues, valuationResidues, Pi.add_apply, Nat.factorial_succ,
          padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), Nat.cast_add]
        exact add_comm _ _
      rw [← Nat.add_assoc, step, ih, Finset.sum_range_succ, add_assoc]

/-- The Chinese remainder theorem permits independent choices of the valuations at one index. -/
private lemma exists_valuationResidues {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {m : ℕ} [NeZero m] (H B : ℕ) (g : ↥s → ZMod m) :
    ∃ t : ℕ, B < t ∧ (∀ p : ↥s, p.val ^ H ∣ t) ∧ valuationResidues s m t = g := by
  classical
  let e (p : ↥s) := H * m + (g p).val
  let d (p : ↥s) := p.val ^ (e p + 1)
  have hd (p : ↥s) : 0 < d p := pow_pos (hs _ p.property).pos _
  let r := Nat.chineseRemainderOfFinset (fun p : ↥s => p.val ^ e p) d Finset.univ
    (fun p _ => (hd p).ne') (by
      intro p _ q _ hpq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs _ p.property)
        (hs _ q.property)).2 (fun h => hpq (Subtype.ext h))))
  let D := ∏ p, d p
  have hD : 0 < D := Finset.prod_pos (fun p _ => hd p)
  let t := D * (B + 1) + r.val
  have ht : B < t := by
    dsimp [t]
    nlinarith
  have hval (p : ↥s) : padicValNat p.val t = e p := by
    have hp := hs _ p.property
    have : Fact (Nat.Prime p.val) := ⟨hp⟩
    have hdiv : d p ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ p)
    have hc : t ≡ p.val ^ e p [MOD d p] :=
      ((Nat.ModEq.modulus_mul_add (m := D) (a := B + 1) (b := r.val)).of_dvd hdiv).trans
        (r.property p (Finset.mem_univ p))
    have hnd : ¬d p ∣ p.val ^ e p :=
      Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) (Nat.pow_lt_pow_right hp.one_lt (by omega))
    rw [← padicValNat.prime_pow (p := p.val) (e p)]
    exact (valuation_congr hp (pow_ne_zero _ hp.ne_zero) (by omega) hc.symm hnd).symm
  refine ⟨t, ht, fun p => ?_, ?_⟩
  · have : Fact (Nat.Prime p.val) := ⟨hs _ p.property⟩
    apply (padicValNat_dvd_iff_le (show t ≠ 0 by omega)).2
    rw [hval]
    exact le_trans (Nat.le_mul_of_pos_right H (NeZero.pos m)) (Nat.le_add_right _ _)
  · funext p
    simp [valuationResidues, hval, e]


private lemma lt_prime_pow_self {p : ℕ} (hp : p.Prime) (n : ℕ) : n < p ^ n :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)

private lemma repeat_window {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (m A L x : ℕ) (hx : ∀ p : ↥s, p.val ^ (A + L) ∣ x) {j : ℕ} (hj : j ≤ L) :
    factorialResidues s m (x + A + j) =
      factorialResidues s m (A + j) + (factorialResidues s m (x + A) - factorialResidues s m A) := by
  have hsums : (∑ i ∈ Finset.range j, valuationResidues s m (x + A + i + 1)) =
      ∑ i ∈ Finset.range j, valuationResidues s m (A + i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    funext p
    have hp := hs _ p.property
    have hlarge : A + i + 1 < p.val ^ (A + L) :=
      (by have := Finset.mem_range.mp hi; omega : A + i + 1 ≤ A + L).trans_lt
        (lt_prime_pow_self hp _)
    have hmod : x + A + i + 1 ≡ A + i + 1 [MOD p.val ^ (A + L)] := by
      simpa [Nat.add_assoc] using (hx p).modEq_zero_nat.add_right (A + i + 1)
    unfold valuationResidues
    rw [valuation_congr hp (by omega) (by omega) hmod.symm
      (Nat.not_dvd_of_pos_of_lt (by omega) hlarge)]
  rw [factorialResidues_segment hs m (x + A) j, factorialResidues_segment hs m A j, hsums]
  abel

/-- Changing the valuations at the pivot changes the sum between the windows by exactly
the change at that index. The other increments are fixed by congruences. -/
private lemma pivot_change {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (m A M x x₀ : ℕ) (hAM : A < M)
    (hx : ∀ p : ↥s, p.val ^ (A + M) ∣ x + M)
    (hx₀ : ∀ p : ↥s, p.val ^ (A + M) ∣ x₀ + M) :
    factorialResidues s m (x + A + M) - factorialResidues s m (x + A) =
      factorialResidues s m (x₀ + A + M) - factorialResidues s m (x₀ + A) +
        (valuationResidues s m (x + M) - valuationResidues s m (x₀ + M)) := by
  let pivot := M - (A + 1)
  have hpivot : A + pivot + 1 = M := by dsimp [pivot]; omega
  have hpivot_mem : pivot ∈ Finset.range M := by rw [Finset.mem_range]; omega
  let f (z i : ℕ) := valuationResidues s m (z + A + i + 1)
  have hsum : (∑ i ∈ (Finset.range M).erase pivot, f x i) =
      ∑ i ∈ (Finset.range M).erase pivot, f x₀ i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiNe := (Finset.mem_erase.mp hi).1
    have hiLt := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    funext p
    have hp := hs _ p.property
    have hlarge := lt_prime_pow_self hp (A + M)
    have hm : x + M ≡ x₀ + M [MOD p.val ^ (A + M)] :=
      (hx p).modEq_zero_nat.trans (hx₀ p).zero_modEq_nat
    have hmod : x + A + i + 1 ≡ x₀ + A + i + 1 [MOD p.val ^ (A + M)] := by
      simpa [Nat.add_assoc] using (hm.add_right_cancel' M).add_right (A + i + 1)
    have hnd : ¬p.val ^ (A + M) ∣ x + A + i + 1 := by
      intro hd
      have hc : x + (A + i + 1) ≡ x + M [MOD p.val ^ (A + M)] := by
        simpa [Nat.add_assoc] using hd.modEq_zero_nat.trans (hx p).zero_modEq_nat
      have heq := (hc.add_left_cancel' x).eq_of_lt_of_lt
        (by omega : A + i + 1 < p.val ^ (A + M)) (by omega : M < p.val ^ (A + M))
      exact hiNe (by omega)
    change (padicValNat p.val (x + A + i + 1) : ZMod m) =
      (padicValNat p.val (x₀ + A + i + 1) : ZMod m)
    rw [valuation_congr hp (by omega) (by omega) hmod hnd]
  have hpivot_apply (z : ℕ) : f z pivot = valuationResidues s m (z + M) := by
    simp [f, Nat.add_assoc, ← hpivot]
  rw [factorialResidues_segment hs m (x + A) M, factorialResidues_segment hs m (x₀ + A) M]
  change factorialResidues s m (x + A) + (∑ i ∈ Finset.range M, f x i) -
      factorialResidues s m (x + A) =
    factorialResidues s m (x₀ + A) + (∑ i ∈ Finset.range M, f x₀ i) -
      factorialResidues s m (x₀ + A) +
        (valuationResidues s m (x + M) - valuationResidues s m (x₀ + M))
  rw [← Finset.sum_erase_add _ (f x) hpivot_mem,
    ← Finset.sum_erase_add _ (f x₀) hpivot_mem, hsum, hpivot_apply, hpivot_apply]
  abel


/-- Every vector of residues of factorial valuations occurs beyond any prescribed bound.
The recurrence of finite blocks of valuation differences uses Berend's argument in
On the parity of exponents in the factorization of n!, Lemma 3 (1997).
Two copies of a block covering all residues in the tail give translations that
permute the range. The Chinese remainder theorem controls their difference at the
index between the two copies. This gives the existence consequence of the joint
distribution theorem of Berend and Kolesnik (2007) needed here. -/
private lemma factorialResidues_surjective_tail {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {m : ℕ} [NeZero m] (A : ℕ) (target : ↥s → ZMod m) :
    ∃ k ≥ A, factorialResidues s m k = target := by
  classical
  let G := ↥s → ZMod m
  let F := factorialResidues s m
  let S := Finset.univ.filter (fun y : G => ∃ j : ℕ, F (A + j) = y)
  have memS {y : G} : y ∈ S ↔ ∃ j : ℕ, F (A + j) = y := by simp [S]
  let index (y : G) := if h : y ∈ S then Classical.choose (memS.mp h) else 0
  let L := S.sup index
  have in_window {y : G} (hy : y ∈ S) : ∃ j ≤ L, F (A + j) = y := by
    refine ⟨index y, Finset.le_sup hy, ?_⟩
    simpa only [index, dif_pos hy] using Classical.choose_spec (memS.mp hy)
  have shift (x : ℕ) (hx : ∀ p : ↥s, p.val ^ (A + L) ∣ x) :
      S.image (fun y => y + (F (x + A) - F A)) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, hj, hEq⟩ := in_window hz
      refine memS.mpr ⟨x + j, ?_⟩
      rw [show A + (x + j) = x + A + j by omega, ← hEq]
      exact repeat_window hs m A L x hx hj
    · rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  let P := ∏ p : ↥s, p.val ^ (A + L)
  let M := P * (A + L + 1)
  have hP : 0 < P := Finset.prod_pos (fun p _ => pow_pos (hs _ p.property).pos _)
  have hLM : A + L < M := by
    dsimp [M]
    nlinarith
  have hAM : A < M := by omega
  have hM (p : ↥s) : p.val ^ (A + L) ∣ M :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ p)) _
  have pivot (g : G) : ∃ x : ℕ, (∀ p : ↥s, p.val ^ (A + M) ∣ x + M) ∧
      valuationResidues s m (x + M) = g := by
    obtain ⟨t, ht, hd, hv⟩ := exists_valuationResidues hs (A + M) M g
    refine ⟨t - M, ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel ht.le] using hd
    · simpa only [Nat.sub_add_cancel ht.le] using hv
  obtain ⟨x₀, hx₀, hv₀⟩ := pivot 0
  let δ := F (x₀ + A + M) - F (x₀ + A)
  obtain ⟨x, hx, hv⟩ := pivot (target - (F A + δ))
  have hdiff : F (x + A + M) - F (x + A) = target - F A := by
    have h := pivot_change hs m A M x x₀ hAM hx hx₀
    rw [hv, hv₀, sub_zero] at h
    calc
      _ = δ + (target - (F A + δ)) := h
      _ = _ := by abel
  have hright (p : ↥s) : p.val ^ (A + L) ∣ x + M :=
    (Nat.pow_dvd_pow _ (by omega : A + L ≤ A + M)).trans (hx p)
  have hleft (p : ↥s) : p.val ^ (A + L) ∣ x := by
    simpa using Nat.dvd_sub (hright p) (hM p)
  have hFA : F A ∈ S := memS.mpr ⟨0, by simp⟩
  have hFA_image : F A ∈ S.image (fun y => y + (F (x + A) - F A)) := by
    rw [shift x hleft]
    exact hFA
  obtain ⟨y, hy, hleft_eq⟩ := Finset.mem_image.mp hFA_image
  have htarget_eq : y + (F (x + M + A) - F A) = target := by
    have hindex : x + M + A = x + A + M := by omega
    rw [hindex]
    calc
      y + (F (x + A + M) - F A) =
          (y + (F (x + A) - F A)) + (F (x + A + M) - F (x + A)) := by abel
      _ = target := by rw [hleft_eq, hdiff]; abel
  have htarget_image : target ∈ S.image (fun y => y + (F (x + M + A) - F A)) :=
    Finset.mem_image.mpr ⟨y, hy, htarget_eq⟩
  rw [shift (x + M) hright] at htarget_image
  obtain ⟨j, hj⟩ := memS.mp htarget_image
  exact ⟨A + j, Nat.le_add_right _ _, hj⟩


open OMA.S_oeis_a240905

private lemma exists_minFD_of_isFD {t : ℕ} (ht : IsFD t) :
    ∃ k : ℕ, minFD k.factorial = t := by
  classical
  obtain ⟨p, j, hp, rfl⟩ := ht
  let e := 2 ^ j
  let t := p ^ e
  change ∃ k : ℕ, minFD k.factorial = t
  let s := (Finset.range (t + 1)).filter Nat.Prime
  let m := 2 ^ (t + 1)
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have memS {q : ℕ} : q ∈ s ↔ Nat.Prime q ∧ q ≤ t := by
    simp [s, and_comm]
  have hs : ∀ q ∈ s, Nat.Prime q := fun _ hq => (memS.mp hq).1
  have hpt : p ≤ t := Nat.le_pow (Nat.two_pow_pos _)
  have hj : j < t := Nat.lt_two_pow_self.trans (lt_prime_pow_self hp e)
  let target (q : ↥s) : ZMod m := if q.val = p then (e : ZMod m) else 0
  obtain ⟨k, hk, hpattern⟩ := factorialResidues_surjective_tail hs t target
  have exponent_pos {q : ℕ} (hq : Nat.Prime q) (hqt : q ≤ t) :
      0 < padicValNat q k.factorial := by
    have : Fact (Nat.Prime q) := ⟨hq⟩
    exact one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) (hq.dvd_factorial.mpr (hqt.trans hk))
  have hcongr : padicValNat p k.factorial ≡ e [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [factorialResidues, target] using congrFun hpattern ⟨p, memS.mpr ⟨hp, hpt⟩⟩
  have he_lt : e < m := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j < t + 1)
  have heval : padicValNat 2 (padicValNat p k.factorial) = j := by
    rw [← valuation_congr Nat.prime_two (Nat.ne_of_gt (Nat.two_pow_pos j))
      (exponent_pos hp hpt).ne' hcongr.symm (Nat.not_dvd_of_pos_of_lt (Nat.two_pow_pos j) he_lt)]
    exact padicValNat.prime_pow j
  let f (q : ℕ) := q ^ (2 ^ (padicValNat 2 (padicValNat q k.factorial)))
  have hfp : f p = t := by simp [f, heval, t, e]
  refine ⟨k, ?_⟩
  change sInf (f '' (k.factorial.primeFactors : Set ℕ)) = t
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨p, Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr
      ⟨hp, hp.dvd_factorial.mpr (hpt.trans hk), Nat.factorial_ne_zero _⟩), hfp⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hprime := (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hq)).1
    by_cases hqp : q = p
    · rw [hqp, hfp]
    by_cases hqt : q ≤ t
    · have hzero : (padicValNat q k.factorial : ZMod m) = (0 : ℕ) := by
        simpa [factorialResidues, target, hqp] using
          congrFun hpattern ⟨q, memS.mpr ⟨hprime, hqt⟩⟩
      have hdvd : m ∣ padicValNat q k.factorial :=
        Nat.modEq_zero_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hzero)
      have hlarge : t + 1 ≤ padicValNat 2 (padicValNat q k.factorial) :=
        (padicValNat_dvd_iff_le (exponent_pos hprime hqt).ne').mp hdvd
      calc
        t ≤ 2 ^ (t + 1) := (Nat.le_succ t).trans (Nat.lt_two_pow_self.le)
        _ ≤ 2 ^ padicValNat 2 (padicValNat q k.factorial) :=
          Nat.pow_le_pow_right (by decide) hlarge
        _ ≤ f q := (lt_prime_pow_self hprime _).le
    · exact (le_of_not_ge hqt).trans (Nat.le_pow (Nat.two_pow_pos _))

private lemma isFD_nth (i : ℕ) : IsFD (Nat.nth IsFD i) := by
  apply Nat.nth_mem_of_infinite
  exact Nat.infinite_setOfPred_prime.mono (fun p hp => ⟨p, 0, hp, by simp⟩)

end Proof_S_oeis_a240905

theorem OMA.solution : type_of% @OMA.S_oeis_a240905.main := by
  intro n _
  exact Proof_S_oeis_a240905.exists_minFD_of_isFD (Proof_S_oeis_a240905.isFD_nth (n - 1))
