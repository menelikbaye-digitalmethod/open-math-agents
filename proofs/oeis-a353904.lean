import OMAStatements.S_oeis_a353904

/-!
# The greedy decimal permutation in OEIS A353904

Scott R. Shannon conjectured that choosing the least unused compatible positive integer
visits every positive integer. A permanently omitted value would make every sufficiently
large neighbour of it unavailable. We construct a smaller common neighbour by a finite
sieve over decimal words and use the greedy rule to force infinite strict descent.

Source: https://oeis.org/A353904
-/

/- Uniformly sample all subsets of the available decimal positions. Each selected position adds one to the digit at that position. -/
section
open Finset

namespace DigitPermutation
noncomputable section

def wordValue (s : Finset ℕ) : ℕ := ∑ i ∈ s, 10^i

def words (L : ℕ) : Finset (Finset ℕ) := (range L).powerset

@[simp] theorem words_card (L : ℕ) : (words L).card = 2^L := by simp [words]

def sample (C D : ℕ) (s : Finset ℕ) : ℕ := C + 10^D * wordValue s

def average {ι : Type*} (Ω : Finset ι) (f : ι → ℝ) : ℝ := (∑ w ∈ Ω, f w) / Ω.card

def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem indicator_true {P : Prop} (h : P) : indicator P = 1 := by simp [indicator, h]
theorem indicator_false {P : Prop} (h : ¬P) : indicator P = 0 := by simp [indicator, h]

def divisibilityMass (L C D q : ℕ) : ℝ :=
  average (words L) fun w => indicator (q ∣ sample C D w)

end
end DigitPermutation

end

/- A common smaller neighbour above each prescribed bound suffices both to continue the greedy sequence and to prove that it covers every positive integer. -/
section
open OMA.S_oeis_a353904 Filter

namespace DigitPermutation

def CommonSmaller : Prop :=
  ∀ t : ℕ, 0 < t → ∀ B : ℕ, ∃ A : ℕ, ∀ x ≥ A, ∃ u : ℕ,
    B < u ∧ u < x ∧ x.Coprime u ∧ DigitsDiffer x u ∧ u.Coprime t ∧ DigitsDiffer u t

theorem injective_of_greedy {a : ℕ → ℕ} (ha : IsA353904 a) : Function.Injective a := by
  intro i j h
  have unequal : ∀ {m n : ℕ}, m < n → a m ≠ a n := by
    intro m n hmn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (ha.2 n).1.2.1 m (by omega)
  rcases lt_trichotomy i j with hi | hi | hi
  · exact (unequal hi h).elim
  · exact hi
  · exact (unequal hi h.symm).elim

theorem covers_of_commonSmaller (hbridge : CommonSmaller) {a : ℕ → ℕ}
    (ha : IsA353904 a) : Set.range a = Set.Ioi 0 := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => simp [ha.1]
    | succ i => exact (ha.2 i).1.1
  · intro ht
    change 0 < t at ht
    by_contra hmiss
    have omitted (i : ℕ) : a i ≠ t := fun h => hmiss ⟨i, h⟩
    have grows := tendsto_atTop.1 (injective_of_greedy ha).nat_tendsto_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.1 (grows (t + 1))
    let B := max t ((Finset.range (N + 1)).sup a)
    have unavailable {u : ℕ} (hu : B < u) (hc : u.Coprime t) (hd : DigitsDiffer u t) :
        ∀ i, a i ≠ u := by
      intro i hi
      by_cases hiN : i < N
      · have hsmall : a i ≤ (Finset.range (N + 1)).sup a :=
          Finset.le_sup (Finset.mem_range.mpr (by omega : i < N + 1))
        exact (not_lt_of_ge (le_trans hsmall (le_max_right _ _))) (hi ▸ hu)
      · have htu : t < u := lt_of_le_of_lt (le_max_left _ _) hu
        have hcand : IsCandidate a i t :=
          ⟨ht, fun j _ => omitted j, hi ▸ hc, by omega, hi ▸ hd⟩
        have hx := (ha.2 i).2 hcand
        have hg := hN (i + 1) (by omega)
        omega
    obtain ⟨A, hA⟩ := hbridge t ht B
    obtain ⟨K, hK⟩ := eventually_atTop.1 (grows A)
    apply not_strictAnti_of_wellFoundedLT (fun j => a (K + j))
    apply strictAnti_nat_of_succ_lt
    intro j
    obtain ⟨u, hu, hux, hc, hd, hct, hdt⟩ := hA _ (hK (K + j) (by omega))
    have hpos : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hu
    have hcand : IsCandidate a (K + j) u :=
      ⟨hpos, fun i _ => unavailable hu hct hdt i, hc, by omega, hd⟩
    exact ((ha.2 (K + j)).2 hcand).trans_lt hux

private noncomputable def greedy (n : ℕ) : ℕ :=
  if h : n = 0 then 1 else
    sInf {k : ℕ | 0 < k ∧ (∀ i : Fin n, greedy i.val ≠ k) ∧
      (greedy (n - 1)).Coprime k ∧ k ≠ greedy (n - 1) + 1 ∧
      DigitsDiffer (greedy (n - 1)) k}
termination_by n
decreasing_by all_goals first | exact Fin.isLt _ | omega

private theorem greedy_zero : greedy 0 = 1 := by rw [greedy]; simp

private theorem greedy_succ (n : ℕ) :
    greedy (n + 1) = sInf {k : ℕ | IsCandidate greedy n k} := by
  rw [greedy]
  simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, IsCandidate, Fin.forall_iff]
  simp

theorem exists_of_commonSmaller (hbridge : CommonSmaller) :
    ∃ a, IsA353904 a ∧ Function.Injective a ∧ Set.range a = Set.Ioi 0 := by
  have step (n : ℕ) (hn : 0 < greedy n) :
      IsLeast {k : ℕ | IsCandidate greedy n k} (greedy (n + 1)) := by
    let B := (Finset.range (n+1)).sup greedy + 1
    obtain ⟨A, hA⟩ := hbridge (greedy n) hn B
    obtain ⟨u, hu, _, _, _, hcu, hdu⟩ := hA A le_rfl
    have small {i : ℕ} (hi : i ≤ n) : greedy i + 1 ≤ B :=
      Nat.add_le_add_right (Finset.le_sup (Finset.mem_range.mpr (by omega : i < n+1))) 1
    have flip {l r : List ℕ} (hd : ∀ z ∈ l.zip r, z.1 ≠ z.2) :
        ∀ z ∈ r.zip l, z.1 ≠ z.2 := by
      induction l generalizing r with
      | nil => simp
      | cons x xs ih =>
        cases r with
        | nil => simp
        | cons y ys =>
          simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hd ⊢
          exact ⟨hd.1.symm, ih hd.2⟩
    have cand : IsCandidate greedy n u :=
      ⟨by omega, fun i hi => by have := small hi; omega, hcu.symm,
        by have := small (le_refl n); omega, flip hdu⟩
    rw [greedy_succ]
    exact ⟨Nat.sInf_mem ⟨u, cand⟩, fun _ h => Nat.sInf_le h⟩
  have pos (n : ℕ) : 0 < greedy n := by
    induction n with
    | zero => simp [greedy_zero]
    | succ n ih => exact (step n ih).1.1
  have h : IsA353904 greedy := ⟨greedy_zero, fun n => step n (pos n)⟩
  exact ⟨greedy, h, injective_of_greedy h, covers_of_commonSmaller hbridge h⟩

end DigitPermutation

end

/- For moduli coprime to ten, finite Fourier inversion gives a uniform divisibility estimate for the binary choices. A block of decimal positions contracts each nontrivial frequency. -/
section
open Finset Complex

namespace DigitPermutation

noncomputable section

variable {q : ℕ} [NeZero q]

private def phase (k : ZMod q) (n : ℕ) : ℂ :=
  ZMod.stdAddChar ((n : ZMod q) * k)

@[simp] private theorem norm_phase (k : ZMod q) (n : ℕ) : ‖phase k n‖ = 1 := by
  exact Circle.norm_coe _

private theorem phase_add (k : ZMod q) (m n : ℕ) :
    phase k (m+n) = phase k m * phase k n := by
  simp [phase, add_mul, AddChar.map_add_eq_mul]

private theorem phase_mul (k : ZMod q) (m n : ℕ) :
    phase k (m*n) = phase ((m : ZMod q)*k) n := by
  unfold phase
  push_cast
  congr 1
  ring

private theorem phase_as_pow (k : ZMod q) (n : ℕ) :
    phase k n = (phase k 1)^n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [phase_add, ih, pow_succ]

private theorem phase_far {k : ZMod q} (hk : k ≠ 0) :
    ∃ m : ℕ, m < q ∧ 1 ≤ ‖1 - phase k m‖ := by
  by_contra! h
  have hpos (a : ZMod q) : 0 < (ZMod.stdAddChar (a*k)).re := by
    have hsmall := h a.val a.val_lt
    simp [phase] at hsmall
    have h := Complex.re_le_norm (1 - ZMod.stdAddChar (a*k))
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith
  have hz := AddChar.sum_mulShift (ψ := ZMod.stdAddChar) k (ZMod.isPrimitive_stdAddChar q)
  rw [if_neg hk] at hz
  have hs := congrArg Complex.re hz
  simp [Complex.re_sum] at hs
  exact (ne_of_gt (Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty)) hs

private theorem gap_mul {z w : ℂ} (hz : ‖z‖ = 1) :
    ‖1-z*w‖ ≤ ‖1-z‖ + ‖1-w‖ := by
  calc
    ‖1-z*w‖ = ‖(1-z)+z*(1-w)‖ := by congr 1; ring
    _ ≤ ‖1-z‖ + ‖z*(1-w)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, hz, one_mul]

private theorem gap_pow {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖1-z^n‖ ≤ (n:ℝ)*‖1-z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h := gap_mul (z := z^n) (w := z) (by simp [hz])
    push_cast
    linarith

private theorem digit_gap (δ : ℝ) (b : ℕ) (k : ZMod q)
    (h : ∀ i < b, ‖1-phase k (10^i)‖ ≤ δ) (m : ℕ) (hm : m < 10^b) :
    ‖1-phase k m‖ ≤ 9*(b:ℝ)*δ := by
  induction b generalizing k m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this, phase]
  | succ b ih =>
    have hlow : ‖1-phase k 1‖ ≤ δ := by simpa using h 0 (Nat.zero_lt_succ b)
    have hhigh (i : ℕ) (hi : i < b) : ‖1-phase (10*k) (10^i)‖ ≤ δ := by
      simpa [pow_succ', phase_mul] using h (i+1) (by omega)
    have hdiv : m/10 < 10^b := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hm)
    have a := ih _ hhigh _ hdiv
    have r := gap_pow (norm_phase k 1) (m%10)
    rw [← phase_as_pow] at r
    have hrem : (m%10:ℕ) ≤ 9 := by omega
    have hrem' : ((m%10:ℕ):ℝ) ≤ 9 := by exact_mod_cast hrem
    have c : ‖1-phase k (m%10)‖ ≤ 9*δ :=
      r.trans (mul_le_mul hrem' hlow (norm_nonneg _) (by norm_num))
    have hh : phase k m = phase k (m%10) * phase (10*k) (m/10) := by
      conv_lhs => rw [← Nat.mod_add_div m 10]
      rw [phase_add, phase_mul]
      norm_num
    rw [hh]
    have e := gap_mul (z := phase k (m%10)) (w := phase (10*k) (m/10)) (norm_phase _ _)
    push_cast
    linarith

private theorem block_gap {k : ZMod q} (hk : k ≠ 0) {b : ℕ} (hb : 0 < b)
    (hq : q ≤ 10^b) :
    ∃ i < b, 1 / (18*(b:ℝ)) ≤ ‖1-phase k (10^i)‖ := by
  by_contra! h
  obtain ⟨m, hm, hfar⟩ := phase_far hk
  have h' := digit_gap (1/(18*(b:ℝ))) b k
    (fun i hi => (h i hi).le) m (hm.trans_le hq)
  have hhalf : 9*(b:ℝ)*(1/(18*(b:ℝ))) = 1/2 := by field_simp; ring
  linarith

private def amplitude (k : ZMod q) (n : ℕ) : ℝ := ‖(1+phase k n)/2‖

private theorem amplitude_le_one (k : ZMod q) (n : ℕ) : amplitude k n ≤ 1 := by
  have h := norm_add_le (1:ℂ) (phase k n)
  simpa [amplitude, norm_div] using (show ‖1+phase k n‖ / 2 ≤ (1:ℝ) by
    simp only [norm_one, norm_phase] at h; linarith)

private theorem amplitude_nonneg (k : ZMod q) (n : ℕ) : 0 ≤ amplitude k n := norm_nonneg _

private theorem amplitude_loss (k : ZMod q) (n : ℕ) :
    ‖1-phase k n‖^2 ≤ 8*(1-amplitude k n) := by
  have h := amplitude_le_one k n
  have h' := amplitude_nonneg k n
  have hz := norm_phase k n
  have hsum : ‖1+phase k n‖^2 + ‖1-phase k n‖^2 = 4 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have ha : amplitude k n = ‖1+phase k n‖ / 2 := by simp [amplitude]
  nlinarith [sq_nonneg (1-amplitude k n)]

private def attenuation (k : ZMod q) (d L : ℕ) : ℝ :=
  ∏ i ∈ range L, amplitude k (10^(d+i))

private theorem attenuation_nonneg (k : ZMod q) (d L : ℕ) : 0 ≤ attenuation k d L :=
  Finset.prod_nonneg (fun _ _ => amplitude_nonneg _ _)

private theorem attenuation_le_one (k : ZMod q) (d L : ℕ) : attenuation k d L ≤ 1 :=
  Finset.prod_le_one (fun _ _ => amplitude_nonneg _ _) (fun _ _ => amplitude_le_one _ _)

private theorem attenuation_add (k : ZMod q) (d n m : ℕ) :
    attenuation k d (n+m) = attenuation k d n * attenuation k (d+n) m := by
  simp only [attenuation, prod_range_add, Nat.add_assoc]

private theorem attenuation_block {k : ZMod q} (hk : k ≠ 0) (hc : Nat.Coprime 10 q)
    (d : ℕ) {b : ℕ} (hb : 0 < b) (hq : q ≤ 10^b) :
    attenuation k d b ≤ (2592*(b:ℝ)^2)/(2592*(b:ℝ)^2+1) := by
  have hu : IsUnit ((10:ZMod q)^d) := ((ZMod.isUnit_iff_coprime 10 q).2 hc).pow d
  have hne : (10:ZMod q)^d*k ≠ 0 :=
    fun h => hk (hu.mul_right_injective (h.trans (mul_zero _).symm))
  obtain ⟨i, hi, hf⟩ := block_gap hne hb hq
  have hshift : phase ((10:ZMod q)^d*k) (10^i) = phase k (10^(d+i)) := by
    rw [pow_add, phase_mul]; norm_num
  rw [hshift] at hf
  let v := amplitude k (10^(d+i))
  have hv : v ≤ 1 := amplitude_le_one _ _
  have hbig := (div_le_iff₀ (by positivity : 0 < 18*(b:ℝ))).mp hf
  have e := mul_le_mul_of_nonneg_left (amplitude_loss k (10^(d+i))) (sq_nonneg (18*(b:ℝ)))
  change _ ≤ (18*(b:ℝ))^2*(8*(1-v)) at e
  have hrat : v ≤ (2592*(b:ℝ)^2)/(2592*(b:ℝ)^2+1) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hbig]
  apply le_trans _ hrat
  unfold attenuation
  rw [← prod_erase_mul _ _ (mem_range.mpr hi)]
  exact mul_le_of_le_one_left (amplitude_nonneg _ _)
    (Finset.prod_le_one (fun _ _ => amplitude_nonneg _ _) (fun _ _ => amplitude_le_one _ _))

private theorem half_epoch {e : ℕ} (he : 0 < e) :
    ((e:ℝ)/((e:ℝ)+1))^e ≤ 1/2 := by
  have h := one_add_mul_le_pow (a := 1/(e:ℝ))
    ((by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) e
  have hev : (e:ℝ) ≠ 0 := by positivity
  have hr : (e:ℝ) / ((e:ℝ)+1) = (1 + 1/(e:ℝ))⁻¹ := by
    field_simp
  rw [hr, inv_pow, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  convert! h using 1
  field_simp
  ring

private theorem attenuation_precision {k : ZMod q} (hk : k ≠ 0) (hc : Nat.Coprime 10 q)
    (d b L J : ℕ) (hb : 0 < b) (hq : q ≤ 10^b)
    (hL : J*(2592*b^2)*b ≤ L) : attenuation k d L ≤ (1/2:ℝ)^J := by
  let e := 2592*b^2
  let ratio : ℝ := (e:ℝ)/((e:ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  have hratio : 0 ≤ ratio := by dsimp [ratio]; positivity
  have rep (j : ℕ) : attenuation k d (j*b) ≤ ratio^j := by
    induction j with
    | zero => simp [attenuation]
    | succ j ih =>
      rw [Nat.succ_mul, attenuation_add, pow_succ]
      have block := attenuation_block hk hc (d+j*b) hb hq
      apply mul_le_mul ih _ (attenuation_nonneg _ _ _) (pow_nonneg hratio _)
      simpa [ratio,e] using block
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hL
  rw [hr, attenuation_add]
  calc
    _ ≤ attenuation k d (J*e*b) := mul_le_of_le_one_right (attenuation_nonneg _ _ _)
      (attenuation_le_one _ _ _)
    _ ≤ ratio^(J*e) := rep _
    _ = (ratio^e)^J := by rw [Nat.mul_comm J e, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hratio _) (half_epoch he) J

private theorem phase_word (k : ZMod q) (D : ℕ) (s : Finset ℕ) :
    phase k (10^D*wordValue s) = ∏ i ∈ s, phase k (10^(D+i)) := by
  induction s using Finset.induction_on with
  | empty => simp [wordValue,phase]
  | @insert a s ha ih =>
    rw [wordValue, sum_insert ha, mul_add, phase_add, ← pow_add, prod_insert ha]
    exact congrArg (_ * ·) ih

private def charMean (k : ZMod q) (L C D : ℕ) : ℂ :=
  (∑ w ∈ words L, phase k (sample C D w)) / 2^L

private theorem norm_charMean (k : ZMod q) (L C D : ℕ) :
    ‖charMean k L C D‖ = attenuation k D L := by
  have hs : ∑ w ∈ words L, phase k (sample C D w) =
      phase k C * ∏ i ∈ range L, (1+phase k (10^(D+i))) := by
    simp only [sample, phase_add, phase_word, ← mul_sum, words, prod_one_add]
  rw [charMean, hs, norm_div, norm_mul, norm_phase, one_mul, norm_prod]
  simp [attenuation, amplitude, Finset.prod_div_distrib]

private theorem phase_ortho (n : ℕ) :
    ∑ k : ZMod q, phase k n = (q:ℂ)*(indicator (q ∣ n):ℂ) := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar) (n : ZMod q)
    (ZMod.isPrimitive_stdAddChar q)
  simp only [ZMod.card, ZMod.natCast_eq_zero_iff] at h
  rw [show (∑ k : ZMod q, phase k n) = ∑ k : ZMod q, ZMod.stdAddChar (k*(n:ZMod q)) by
    simp [phase, mul_comm], h]
  by_cases hn : q ∣ n <;> simp [indicator,hn]

private theorem sum_charMean (L C D : ℕ) :
    ∑ k : ZMod q, charMean k L C D = (q:ℂ)*(divisibilityMass L C D q:ℂ) := by
  simp only [charMean, ← Finset.sum_div]
  rw [sum_comm]
  simp only [phase_ortho, ← mul_sum, divisibilityMass, average, words_card]
  push_cast
  ring

@[simp] private theorem charMean_zero (L C D : ℕ) :
    charMean (0:ZMod q) L C D = 1 := by
  simp [charMean, phase]

theorem small_modulus_bound {q : ℕ} (hqpos : 0 < q) (hc : Nat.Coprime 10 q)
    (L C D b J : ℕ) (hb : 0 < b) (hq : q ≤ 10^b)
    (hL : J*(2592*b^2)*b ≤ L) :
    |divisibilityMass L C D q - 1/(q:ℝ)| ≤ (1/2:ℝ)^J := by
  let : NeZero q := ⟨hqpos.ne'⟩
  let s := (univ : Finset (ZMod q)).erase 0
  have hes : (∑ k ∈ s, charMean k L C D) =
      (q:ℂ)*(divisibilityMass L C D q:ℂ)-1 := by
    have h := sum_erase_add (univ : Finset (ZMod q)) (fun k => charMean k L C D)
      (mem_univ (0:ZMod q))
    rw [charMean_zero, sum_charMean] at h
    exact eq_sub_of_add_eq h
  have hs : s.card ≤ q :=
    (card_le_card (erase_subset _ _)).trans (by simp [ZMod.card])
  have hnorm : ‖(q:ℂ)*(divisibilityMass L C D q:ℂ)-1‖ ≤ (q:ℝ)*(1/2:ℝ)^J := by
    rw [← hes]
    calc
      _ ≤ ∑ k ∈ s, ‖charMean k L C D‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ s, (1/2:ℝ)^J := by
        apply sum_le_sum
        intro k h
        rw [norm_charMean]
        exact attenuation_precision (ne_of_mem_erase h) hc D b L J hb hq hL
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; gcongr
  have hnorm' : |(q:ℝ)*divisibilityMass L C D q-1| ≤ (q:ℝ)*(1/2:ℝ)^J := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hnorm
  have hreal : 0 < (q:ℝ) := by exact_mod_cast hqpos
  rw [show divisibilityMass L C D q - 1/(q:ℝ) =
    ((q:ℝ)*divisibilityMass L C D q-1)/q by field_simp, abs_div, abs_of_pos hreal]
  exact (div_le_iff₀ hreal).2 (by simpa [mul_comm] using hnorm')

end
end DigitPermutation

end

/- For a large prime, fixing all but the lowest free digits leaves at most one word in the zero residue class. -/
section
open Finset

namespace DigitPermutation
noncomputable section

private theorem word_top {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range (n+1)) :
    s.erase n ⊆ range n ∧
    wordValue s = wordValue (s.erase n) + if n ∈ s then 10^n else 0 := by
  constructor
  · intro i hi
    obtain ⟨hne,his⟩ := mem_erase.mp hi
    have := mem_range.mp (hs his)
    exact mem_range.mpr (by omega)
  · by_cases h : n ∈ s
    · simpa [wordValue,h] using (sum_erase_add s (fun i => (10:ℕ)^i) h).symm
    · simp [h]

theorem word_lt {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) : wordValue s < 10^n := by
  induction n generalizing s with
  | zero => simp [Finset.subset_empty.mp (by simpa using hs : s ⊆ ∅),wordValue]
  | succ n ih =>
    obtain ⟨h,he⟩ := word_top hs
    have hlt := ih h
    rw [he,pow_succ]
    split <;> omega

private theorem word_inj {n : ℕ} {s t : Finset ℕ} (hs : s ⊆ range n) (ht : t ⊆ range n)
    (he : wordValue s = wordValue t) : s = t := by
  induction n generalizing s t with
  | zero =>
    have h1 : s = ∅ := by simpa using hs
    have h2 : t = ∅ := by simpa using ht
    exact h1.trans h2.symm
  | succ n ih =>
    obtain ⟨hs',hes⟩ := word_top hs
    obtain ⟨ht',het⟩ := word_top ht
    have hslt := word_lt hs'
    have htlt := word_lt ht'
    by_cases hns : n ∈ s <;> by_cases hnt : n ∈ t
    · simp only [hns,hnt,ite_true] at hes het
      have h := ih hs' ht' (by omega)
      simpa [insert_erase hns,insert_erase hnt] using congrArg (insert n) h
    · simp only [hns,hnt,ite_true,ite_false] at hes het; omega
    · simp only [hns,hnt,ite_true,ite_false] at hes het; omega
    · simp only [hns,hnt,ite_false,add_zero] at hes het
      simpa [hns,hnt] using ih hs' ht' (by omega)

private theorem mass_first_block {p k : ℕ} (hp : 10^k ≤ p) (hcop : Nat.Coprime 10 p)
    (C D : ℕ) : divisibilityMass k C D p ≤ (1/2:ℝ)^k := by
  classical
  have hp' : p ≠ 0 := (lt_of_lt_of_le (by positivity) hp).ne'
  let : NeZero p := ⟨hp'⟩
  let T := (words k).filter fun w => p ∣ sample C D w
  have small : T.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro s t h1 h2
    obtain ⟨hs,ha⟩ := mem_filter.mp h1
    obtain ⟨ht,hb⟩ := mem_filter.mp h2
    have hs' := mem_powerset.mp hs
    have ht' := mem_powerset.mp ht
    have ha' := (ZMod.natCast_eq_zero_iff _ _).2 ha
    have hb' := (ZMod.natCast_eq_zero_iff _ _).2 hb
    have h : ((10:ZMod p)^D)*(wordValue s:ZMod p) =
        ((10:ZMod p)^D)*(wordValue t:ZMod p) := by
      apply add_left_cancel (a := (C:ZMod p))
      simpa [sample] using ha'.trans hb'.symm
    have hu : IsUnit ((10:ZMod p)^D) := ((ZMod.isUnit_iff_coprime 10 p).2 hcop).pow D
    have hg := congrArg ZMod.val (hu.mul_right_injective h)
    rw [ZMod.val_natCast_of_lt ((word_lt hs').trans_le hp),
      ZMod.val_natCast_of_lt ((word_lt ht').trans_le hp)] at hg
    exact word_inj hs' ht' hg
  have hmass : divisibilityMass k C D p = (T.card:ℝ)/2^k := by
    have he : (∑ w ∈ words k, indicator (p ∣ sample C D w)) = ∑ _w ∈ T, (1:ℝ) := by
      rw [show T = (words k).filter (fun w => p ∣ sample C D w) by rfl, sum_filter]
      apply sum_congr rfl
      intro w _
      by_cases hd : p ∣ sample C D w <;> simp [indicator,hd]
    simp [divisibilityMass,average,he]
  rw [hmass,div_pow,one_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast small) (by positivity)

private theorem mass_succ (k C D p : ℕ) :
    divisibilityMass (k+1) C D p =
      (divisibilityMass k C D p + divisibilityMass k (C+10^(D+k)) D p)/2 := by
  classical
  have hsum :
      (∑ s ∈ words (k+1), indicator (p ∣ sample C D s)) =
      (∑ s ∈ words k, indicator (p ∣ sample C D s)) +
        ∑ s ∈ words k, indicator (p ∣ sample (C+10^(D+k)) D s) := by
    unfold words
    rw [Finset.range_add_one, sum_powerset_insert (by simp : k ∉ range k)]
    congr 1
    apply sum_congr rfl
    intro s hs
    have hk : k ∉ s := fun h => (by simpa using (mem_powerset.mp hs h) : False)
    have he : sample C D (insert k s) = sample (C+10^(D+k)) D s := by
      rw [sample,sample,wordValue,sum_insert hk,wordValue,pow_add]
      ring
    rw [he]
  simp only [divisibilityMass,average,words_card,hsum,Nat.cast_pow,Nat.cast_ofNat,
    pow_succ,Nat.cast_mul,div_mul_eq_div_div,add_div]

theorem large_modulus_bound {p L k : ℕ} (hp : 10^k ≤ p) (hcop : Nat.Coprime 10 p)
    (hL : k ≤ L) (C D : ℕ) :
    divisibilityMass L C D p ≤ (1/2:ℝ)^k := by
  induction L, hL using Nat.le_induction generalizing C with
  | base => exact mass_first_block hp hcop _ _
  | succ n _ ih =>
    rw [mass_succ]
    linarith [ih C, ih (C+10^(D+n))]

end
end DigitPermutation

end

/- An odd-order inclusion-exclusion bound and a bound on its omitted ideal terms give the lower bound for the small-prime sieve. -/
section
open Finset

namespace DigitPermutation
noncomputable section

private theorem euler_bounds (P : Finset ℕ) (hp : ∀ p ∈ P, 2 ≤ p) :
    1/((P.card:ℝ)+1) ≤ ∏ p ∈ P, (1-1/(p:ℝ)) ∧
    (∏ p ∈ P, (1+1/(p:ℝ))) ≤ (P.card:ℝ)+1 := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert p S hmax ih =>
    have h2 := hp p (mem_insert_self _ _)
    have hn : p ∉ S := fun h => (hmax p h).false
    obtain ⟨hlo,hup⟩ := ih (fun a ha => hp _ (mem_insert_of_mem ha))
    have hs : S ⊆ Ico 2 p := fun a ha =>
      mem_Ico.mpr ⟨hp _ (mem_insert_of_mem ha),hmax _ ha⟩
    have hcard := card_le_card hs
    rw [Nat.card_Ico] at hcard
    have hle : (S.card:ℝ)+2 ≤ p := by exact_mod_cast (show S.card+2 ≤ p by omega)
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hS : 0 ≤ (S.card:ℝ) := by positivity
    rw [card_insert_of_notMem hn, prod_insert hn, prod_insert hn]
    push_cast
    constructor
    · have hc : 0 ≤ 1-1/(p:ℝ) := by rw [sub_nonneg,div_le_iff₀ hp']; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo hc)
      field_simp
      nlinarith
    · refine le_trans (mul_le_mul_of_nonneg_left hup (by positivity)) ?_
      field_simp
      nlinarith

private def cut (P : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun s => s.card ≤ r)

private def sign (s : Finset ℕ) : ℝ := (-1)^s.card

private def ideal (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1/(p:ℝ))

private theorem ideal_nonneg (s : Finset ℕ) : 0 ≤ ideal s :=
  prod_nonneg (fun _ _ => by positivity)

private theorem weight_sign_abs (s : Finset ℕ) : |sign s| = 1 := by simp [sign,abs_pow]

private theorem cut_sum (P : Finset ℕ) (r : ℕ) (f : Finset ℕ → ℝ) :
    ∑ s ∈ cut P r, f s =
      ∑ j ∈ range (r+1), ∑ s ∈ P.powersetCard j, f s := by
  classical
  have hh : cut P r = (range (r+1)).biUnion (fun j => P.powersetCard j) := by
    ext s
    simp only [cut, mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hs,hr⟩; exact ⟨s.card,by omega,hs,rfl⟩
    · rintro ⟨j,hj,hs,rfl⟩; exact ⟨hs,by omega⟩
  rw [hh,sum_biUnion]
  intro i _ j _ hij
  exact disjoint_left.mpr fun s hi hj =>
    hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

private theorem cut_card_le (P : Finset ℕ) (r : ℕ) :
    ((cut P r).card:ℝ) ≤ (r+1:ℕ)*(((P.card:ℝ)+1)^r) := by
  have h := cut_sum P r (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard] at h
  rw [h]
  calc
    _ ≤ ∑ _j ∈ range (r+1), ((P.card:ℝ)+1)^r := by
      apply sum_le_sum; intro j hj
      have h1 := Nat.choose_le_pow P.card j
      have h2 : P.card^j ≤ (P.card+1)^r :=
        (Nat.pow_le_pow_left (by omega) j).trans
          (Nat.pow_le_pow_right (by omega) (by simpa using hj : j ≤ r))
      exact_mod_cast h1.trans h2
    _ = _ := by simp

private theorem no_factor_indicator (P : Finset ℕ) (m : ℕ) (r : ℕ) (hr : Odd r) :
    (∑ s ∈ cut P r, sign s * indicator (∀ p ∈ s, p ∣ m)) ≤
      indicator (∀ p ∈ P, ¬p ∣ m) := by
  classical
  let T := P.filter (· ∣ m)
  have row (j : ℕ) :
      ∑ s ∈ P.powersetCard j, sign s * indicator (∀ p ∈ s, p ∣ m) =
        (-1:ℝ)^j * T.card.choose j := by
    have hh : (P.powersetCard j).filter (fun s => ∀ p ∈ s, p ∣ m) = T.powersetCard j := by
      ext s
      simp only [T,mem_filter,mem_powersetCard,subset_iff]
      grind
    calc
      _ = ∑ s ∈ P.powersetCard j, if ∀ p ∈ s, p ∣ m then (-1:ℝ)^j else 0 := by
        apply sum_congr rfl
        intro s hs
        by_cases h : ∀ p ∈ s, p ∣ m <;> simp [sign,indicator,h,(mem_powersetCard.mp hs).2]
      _ = _ := by rw [← sum_filter, hh]; simp [card_powersetCard,mul_comm]
  rw [cut_sum]; simp_rw [row]
  cases hT : T.card with
  | zero =>
    have he := card_eq_zero.mp hT
    have hn : ∀ p ∈ P, ¬p ∣ m := by
      intro p hp hpm
      have : p ∈ T := mem_filter.mpr ⟨hp,hpm⟩
      simp [he] at this
    rw [indicator_true hn, sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < i)]; simp
    · simp
  | succ t =>
    have hn : ¬ ∀ p ∈ P, ¬p ∣ m := by
      intro h
      have he : T = ∅ := by ext p; simpa [T] using h p
      simp [he] at hT
    rw [indicator_false hn]
    have he := Int.alternating_sum_range_choose_eq_choose (n := t) (m := r)
    have hi : (∑ k ∈ range (r+1), (-1:ℝ)^k * (t+1).choose k) =
        (-1:ℝ)^r * t.choose r := by exact_mod_cast he
    rw [hi,hr.neg_one_pow]; simp

private theorem ideal_cut_error (P : Finset ℕ) (hp : ∀ p ∈ P, 2 ≤ p) (r : ℕ) :
    1 / ((P.card:ℝ)+1) - ((P.card:ℝ)+1)^2/(2:ℝ)^r ≤
      ∑ s ∈ cut P r, sign s * ideal s := by
  classical
  let rest := P.powerset.filter (fun s => r < s.card)
  have hfull : (∑ s ∈ P.powerset, sign s * ideal s) = ∏ p ∈ P, (1-1/(p:ℝ)) := by
    simp only [sub_eq_add_neg, prod_one_add, sign, ideal, Finset.prod_neg]
  have hsplit : (∑ s ∈ cut P r, sign s * ideal s) +
      ∑ s ∈ rest, sign s * ideal s = ∑ s ∈ P.powerset, sign s * ideal s := by
    simpa [cut,rest,not_le] using
      (sum_filter_add_sum_filter_not P.powerset (fun s : Finset ℕ => s.card ≤ r)
        (fun s => sign s * ideal s))
  have weighted : (∑ s ∈ P.powerset, (2:ℝ)^s.card * ideal s) ≤ ((P.card:ℝ)+1)^2 := by
    have heq : (∑ s ∈ P.powerset, (2:ℝ)^s.card * ideal s) = ∏ p ∈ P,(1+2/(p:ℝ)) := by
      rw [prod_one_add]
      apply sum_congr rfl; intro s _
      simp [ideal,div_eq_mul_inv,prod_mul_distrib]
    rw [heq]
    calc
      _ ≤ ∏ p ∈ P, (1+1/(p:ℝ))^2 := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro p _
        rw [show 2/(p:ℝ) = 2*(1/(p:ℝ)) by ring]
        nlinarith [sq_nonneg (1/(p:ℝ))]
      _ = (∏ p ∈ P, (1+1/(p:ℝ)))^2 := prod_pow ..
      _ ≤ _ := pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) (euler_bounds P hp).2 2
  have tail : (∑ s ∈ rest, sign s * ideal s) ≤ ((P.card:ℝ)+1)^2/(2:ℝ)^r := by
    apply (le_div_iff₀ (by positivity)).2
    rw [sum_mul]
    calc
      _ ≤ ∑ s ∈ rest, (2:ℝ)^s.card * ideal s := by
        apply sum_le_sum
        intro s hs
        have ha : sign s ≤ 1 := (le_abs_self _).trans_eq (weight_sign_abs s)
        have he : (2:ℝ)^r ≤ 2^s.card :=
          pow_le_pow_right₀ (by norm_num) (le_of_lt (mem_filter.mp hs).2)
        have h1 := mul_le_mul_of_nonneg_left ha (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) r)
        calc
          _ = (2^r*sign s)*ideal s := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using h1.trans (by simpa using he)) (ideal_nonneg s)
      _ ≤ ∑ s ∈ P.powerset, (2:ℝ)^s.card * ideal s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s _ _ => mul_nonneg (by positivity) (ideal_nonneg s))
      _ ≤ _ := weighted
  linarith [(euler_bounds P hp).1]

private theorem common_dvd_iff {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∀ p ∈ S, p ∣ n) ↔ (∏ p ∈ S, p) ∣ n := by
  constructor
  · intro hd
    by_cases hn : n = 0
    · simp [hn]
    · have hs : S ⊆ n.primeFactors :=
        fun p h => (Nat.mem_primeFactors_of_ne_zero hn).2 ⟨hp p h,hd p h⟩
      exact (Finset.prod_dvd_prod_of_subset S n.primeFactors id hs).trans n.prod_primeFactors_dvd
  · intro h p hP
    exact (Finset.dvd_prod_of_mem id hP).trans h

theorem sieve_lower (L C D : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (r : ℕ) (hr : Odd r) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ S ⊆ P, S.card ≤ r →
      |divisibilityMass L C D (∏ p ∈ S, p) - 1/((∏ p ∈ S,p : ℕ):ℝ)| ≤ ε) :
    1 / ((P.card:ℝ)+1) - ((P.card:ℝ)+1)^2/(2:ℝ)^r -
        (r+1:ℕ)*((P.card:ℝ)+1)^r*ε ≤
      average (words L) (fun w => indicator (∀ p ∈ P, ¬p ∣ sample C D w)) := by
  classical
  let actual (S : Finset ℕ) :=
    average (words L) (fun w => indicator (∀ p ∈ S, p ∣ sample C D w))
  have he (S : Finset ℕ) (hS : S ∈ cut P r) : |actual S - ideal S| ≤ ε := by
    obtain ⟨hs,hr'⟩ := mem_filter.mp hS
    have hsub := mem_powerset.mp hs
    have hiff := common_dvd_iff (S := S) (fun p h => hp _ (hsub h))
    simpa [actual,ideal,divisibilityMass,one_div,prod_inv_distrib,hiff] using h S hsub hr'
  have hswap : (∑ s ∈ cut P r, sign s * actual s) =
      average (words L) (fun w => ∑ s ∈ cut P r, sign s *
        indicator (∀ p ∈ s, p ∣ sample C D w)) := by
    simp only [actual,average,← mul_div_assoc, mul_sum,← sum_div]
    rw [sum_comm]
  have hact : (∑ s ∈ cut P r, sign s * actual s) ≤
      average (words L) (fun w => indicator (∀ p ∈ P, ¬p ∣ sample C D w)) := by
    rw [hswap,average,average]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun w _ => no_factor_indicator P _ r hr))
      (Nat.cast_nonneg _)
  have hgap : (∑ s ∈ cut P r, sign s * ideal s) - (∑ s ∈ cut P r, sign s * actual s) ≤
      (r+1:ℕ)*((P.card:ℝ)+1)^r*ε := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _s ∈ cut P r, ε := by
        apply sum_le_sum
        intro s hs
        rw [← mul_sub]
        apply (le_abs_self _).trans
        rw [abs_mul,weight_sign_abs,one_mul,abs_sub_comm]
        exact he s hs
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (cut_card_le P r) hε
  linarith [ideal_cut_error P (fun p hh => (hp p hh).two_le) r]

theorem sieve_upper (L C D : ℕ) (P Q : Finset ℕ) (ε : ℝ)
    (h : ∀ w ∈ words L, (∀ p ∈ P, ¬p ∣ sample C D w) → ∃ p ∈ Q, p ∣ sample C D w)
    (hε : ∀ p ∈ Q, divisibilityMass L C D p ≤ ε) :
    average (words L) (fun w => indicator (∀ p ∈ P, ¬p ∣ sample C D w)) ≤ (Q.card:ℝ)*ε := by
  classical
  have h' (w) (hw : w ∈ words L) :
      indicator (∀ p ∈ P, ¬p ∣ sample C D w) ≤ ∑ p ∈ Q, indicator (p ∣ sample C D w) := by
    by_cases hh : ∀ p ∈ P, ¬p ∣ sample C D w
    · obtain ⟨p,hp,hd⟩ := h w hw hh
      rw [indicator_true hh, ← indicator_true hd]
      apply single_le_sum (fun i _ => ?_) hp
      simp [indicator]; split <;> norm_num
    · rw [indicator_false hh]
      apply sum_nonneg
      intro i _; simp [indicator]; split <;> norm_num
  calc
    _ ≤ average (words L) (fun w => ∑ p ∈ Q, indicator (p ∣ sample C D w)) :=
      div_le_div_of_nonneg_right (sum_le_sum h') (Nat.cast_nonneg _)
    _ = ∑ p ∈ Q, divisibilityMass L C D p := by
      simp only [average,divisibilityMass,← sum_div]; rw [sum_comm]
    _ ≤ ∑ _p ∈ Q, ε := sum_le_sum hε
    _ = _ := by simp

end
end DigitPermutation

end

/- At the units position choose a unit modulo ten. At each higher position choose two consecutive nonzero digits which avoid both given digits. -/
section
open Finset OMA.S_oeis_a353904

namespace DigitPermutation

private def decimal (x i : ℕ) := (x / 10^i) % 10

private theorem decimal_succ (x i : ℕ) : decimal x (i+1) = decimal (x/10) i := by
  simp [decimal,pow_succ',Nat.div_div_eq_div_mul]

private def unitDigit (x t : ℕ) : ℕ :=
  if x ≠ 1 ∧ t ≠ 1 then 1 else if x ≠ 3 ∧ t ≠ 3 then 3 else 7

private theorem unit_good (x t : ℕ) :
    0 < unitDigit x t ∧ unitDigit x t < 10 ∧ unitDigit x t ≠ x ∧ unitDigit x t ≠ t ∧
      (unitDigit x t).Coprime 10 := by
  have h1 : (1:ℕ).Coprime 10 := by decide
  have h3 : (3:ℕ).Coprime 10 := by decide
  have h7 : (7:ℕ).Coprime 10 := by decide
  unfold unitDigit
  split <;> (try split) <;> simp_all <;> omega

private def pairBase (x t : ℕ) : ℕ :=
  if x ≠ 1 ∧ x ≠ 2 ∧ t ≠ 1 ∧ t ≠ 2 then 1 else
  if x ≠ 3 ∧ x ≠ 4 ∧ t ≠ 3 ∧ t ≠ 4 then 3 else 5

private theorem pair_good (x t e : ℕ) (he : e ≤ 1) :
    0 < pairBase x t + e ∧ pairBase x t + e < 10 ∧
    pairBase x t + e ≠ x ∧ pairBase x t + e ≠ t := by
  unfold pairBase
  split <;> (try split) <;> omega

private def digitList (x t : ℕ) (s : Finset ℕ) : ℕ → ℕ
  | 0 => unitDigit (decimal x 0) (decimal t 0)
  | i+1 => pairBase (decimal x (i+1)) (decimal t (i+1)) + if i ∈ s then 1 else 0

private theorem digit_good (x t : ℕ) (s : Finset ℕ) (i : ℕ) :
    0 < digitList x t s i ∧ digitList x t s i < 10 ∧
    digitList x t s i ≠ decimal x i ∧ digitList x t s i ≠ decimal t i := by
  cases i with
  | zero =>
    obtain ⟨h1,h2,h3,h4,_⟩ := unit_good (decimal x 0) (decimal t 0)
    exact ⟨h1,h2,h3,h4⟩
  | succ i =>
    apply pair_good
    split <;> decide

private def numeral : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 10 * numeral n (fun i => f (i+1))

private theorem numeral_sum (n : ℕ) (f : ℕ → ℕ) :
    numeral n f = ∑ i ∈ range n, f i * 10^i := by
  induction n generalizing f with
  | zero => simp [numeral]
  | succ n ih =>
    rw [numeral,ih,sum_range_succ',mul_sum]
    simp only [pow_zero,mul_one,pow_succ']
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro i _; ring

private theorem numeral_bounds (n : ℕ) (f : ℕ → ℕ) (hg : ∀ i < n, 0 < f i ∧ f i < 10) :
    numeral n f < 10^n ∧ (0 < n → 10^(n-1) ≤ numeral n f) := by
  induction n generalizing f with
  | zero => simp [numeral]
  | succ n ih =>
    have h0 := hg 0 (by omega)
    obtain ⟨hu,hl⟩ := ih (fun i => f (i+1)) (fun i hi => hg _ (by omega))
    rw [numeral,pow_succ]
    constructor
    · omega
    · intro _
      cases n with
      | zero => simp [numeral]; omega
      | succ n =>
        specialize hl (by omega)
        simp only [Nat.add_sub_cancel] at hl ⊢
        rw [pow_succ]; omega

private theorem numeral_different (n : ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hg : ∀ i < n, 0 < f i ∧ f i < 10 ∧ f i ≠ decimal x i) :
    DigitsDiffer (numeral n f) x := by
  unfold DigitsDiffer
  induction n generalizing f x with
  | zero => simp [numeral]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨hp,hb,hd⟩ := hg 0 (by omega)
    have htail := ih (fun i => f (i+1)) (x/10)
      (fun i hi => by simpa [decimal_succ] using hg (i+1) (by omega))
    rw [numeral,Nat.digits_add _ (by decide) _ _ hb (Or.inl hp.ne'),
      Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx)]
    simp only [List.zip_cons_cons,List.mem_cons,forall_eq_or_imp]
    exact ⟨by simpa [decimal] using hd,htail⟩

private theorem diff_swap {x y : ℕ} (h : DigitsDiffer x y) : DigitsDiffer y x := by
  have flip {l r : List ℕ} (hd : ∀ z ∈ l.zip r, z.1 ≠ z.2) :
      ∀ z ∈ r.zip l, z.1 ≠ z.2 := by
    induction l generalizing r with
    | nil => simp
    | cons x xs ih =>
      cases r with
      | nil => simp
      | cons y ys =>
        simp only [List.zip_cons_cons,List.mem_cons,forall_eq_or_imp] at hd ⊢
        exact ⟨hd.1.symm, ih hd.2⟩
  exact flip h

private theorem encode_sample (x t L : ℕ) (s : Finset ℕ) (hs : s ⊆ range L) :
    sample (numeral (L+1) (digitList x t ∅)) 1 s = numeral (L+1) (digitList x t s) := by
  have he : (range L).filter (· ∈ s) = s := by
    ext i
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hs h)
  have hbits : (∑ i ∈ range L, (if i ∈ s then 1 else 0) * 10^i) = wordValue s := by
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_filter,he,wordValue]
  simp only [numeral,digitList,numeral_sum,notMem_empty,ite_false,add_zero,
    add_mul,sum_add_distrib,hbits,sample,pow_one]
  ring

theorem decimal_cube (x t L : ℕ) : ∃ C : ℕ, ∀ s ∈ words L,
    10^L ≤ sample C 1 s ∧ sample C 1 s < 10^(L+1) ∧
    (sample C 1 s).Coprime 10 ∧ DigitsDiffer x (sample C 1 s) ∧
    DigitsDiffer (sample C 1 s) t := by
  refine ⟨numeral (L+1) (digitList x t ∅),?_⟩
  intro s hs
  rw [encode_sample _ _ _ _ (mem_powerset.mp hs)]
  have hg := digit_good x t s
  obtain ⟨hu,hl⟩ := numeral_bounds (L+1) (digitList x t s)
    (fun i _ => ⟨(hg i).1,(hg i).2.1⟩)
  refine ⟨by simpa using hl (by omega), hu, ?_, diff_swap ?_, ?_⟩
  · rw [numeral,Nat.coprime_add_mul_left_left]
    exact (unit_good _ _).2.2.2.2
  · exact numeral_different _ _ _ (fun i _ => ⟨(hg i).1,(hg i).2.1,(hg i).2.2.1⟩)
  · exact numeral_different _ _ _ (fun i _ => ⟨(hg i).1,(hg i).2.1,(hg i).2.2.2⟩)

end DigitPermutation

end

/- Choose a cutoff for the prime divisors, apply the two divisibility bounds, and prove that some word survives the sieve. -/
section
open Finset

namespace DigitPermutation
noncomputable section

private def order (s : ℕ) := 4*s+1
private def width (s : ℕ) := 4*s*order s
private def precision (s : ℕ) := s*(order s+4)
def demand (s : ℕ) := precision s * (2592*(width s)^2) * width s

theorem enough_digits : ∃ N : ℕ, ∀ n ≥ N,
    demand (n+6) ≤ 2^n ∧ 4*(n+6) ≤ 2^n := by
  have convergence := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : 1 < (2:ℝ))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 convergence).2 (1/10^18) (by norm_num))
  refine ⟨N+1,?_⟩
  intro n hn
  have h := (div_lt_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) n) (by norm_num : (0:ℝ)<10^18)).1
    (hN n (by omega))
  have hbound : 10^18*n^8 ≤ 2^n := by
    exact_mod_cast (show (10:ℝ)^18*(n:ℝ)^8 ≤ 2^n by linarith)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  constructor <;> apply le_trans _ hbound
  · dsimp [demand,precision,order,width]
    ring_nf
    omega
  · simp only [Nat.succ_eq_add_one]
    ring_nf
    omega

private theorem order_le (s : ℕ) (hs : 5 ≤ s) : order s+1 ≤ 2^s := by
  unfold order
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]; omega

theorem coprime_word (L C D m s : ℕ) (hm : 0 < m) (hs : 5 ≤ s)
    (hsize : m.primeFactors.card+1 ≤ 2^s)
    (hL : demand s ≤ L) (hk : 4*s ≤ L)
    (h10 : ∀ w ∈ words L, (sample C D w).Coprime 10) :
    ∃ w ∈ words L, (sample C D w).Coprime m := by
  classical
  let A := m.primeFactors.filter (fun p => ¬p ∣ 10)
  let P := A.filter (· ≤ 10^(4*s))
  let Q := A.filter (10^(4*s) < ·)
  have hP (p) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors
    (mem_filter.mp (mem_filter.mp hp).1).1
  have hQ (p) (hp : p ∈ Q) : p.Prime := Nat.prime_of_mem_primeFactors
    (mem_filter.mp (mem_filter.mp hp).1).1
  have cop10 (p) (hp : p ∈ A) : Nat.Coprime 10 p := by
    obtain ⟨hpf,hnd⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hpf).coprime_iff_not_dvd.2 hnd).symm
  have hpc : P.card ≤ m.primeFactors.card := (card_filter_le ..).trans (card_filter_le ..)
  have hqc : Q.card ≤ m.primeFactors.card := (card_filter_le ..).trans (card_filter_le ..)
  let r := order s
  let J := precision s
  let b := width s
  have hb : 0 < b := by dsimp [b,width,order]; positivity
  have hr : Odd r := ⟨2*s,by dsimp [r,order]; omega⟩
  have approx (S : Finset ℕ) (hS : S ⊆ P) (hsr : S.card ≤ r) :
      |divisibilityMass L C D (∏ p ∈ S,p) - 1/((∏ p ∈ S,p : ℕ):ℝ)| ≤ (1/2:ℝ)^J := by
    have hpos : 0 < ∏ p ∈ S, p := prod_pos (fun p h => (hP p (hS h)).pos)
    have hcop : Nat.Coprime 10 (∏ p ∈ S,p) := Nat.coprime_prod_right_iff.2
      (fun p h => cop10 p (mem_filter.mp (hS h)).1)
    have hsprod : (∏ p ∈ S,p) ≤ 10^b := calc
      _ ≤ ∏ _p ∈ S, 10^(4*s) := prod_le_prod' (fun p hp => (mem_filter.mp (hS hp)).2)
      _ = 10^(4*s*S.card) := by rw [prod_const, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (4*s) hsr)
    exact small_modulus_bound hpos hcop L C D b J hb hsprod hL
  have lo := sieve_lower L C D P hP r hr ((1/2:ℝ)^J) (by positivity) approx
  by_contra! none
  have covered (w) (hw : w ∈ words L) (hn : ∀ p ∈ P, ¬p ∣ sample C D w) :
      ∃ p ∈ Q, p ∣ sample C D w := by
    have hn' := none w hw
    obtain ⟨p,hpp,hpd⟩ := Nat.exists_prime_and_dvd hn'
    have hd := hpd.trans (Nat.gcd_dvd_left (sample C D w) m)
    have hdm := hpd.trans (Nat.gcd_dvd_right (sample C D w) m)
    have ha : p ∈ A := mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hm.ne').2 ⟨hpp,hdm⟩,
      hpp.coprime_iff_not_dvd.1 ((h10 w hw).coprime_dvd_left hd)⟩
    exact ⟨p,mem_filter.mpr ⟨ha,lt_of_not_ge (fun h => hn p (mem_filter.mpr ⟨ha,h⟩) hd)⟩,hd⟩
  have upper := sieve_upper L C D P Q ((1/2:ℝ)^(4*s)) covered
    (fun p hp => large_modulus_bound (mem_filter.mp hp).2.le (cop10 p (mem_filter.mp hp).1) hk C D)
  let H : ℝ := 2^s
  have hH : 4 ≤ H := by dsimp [H]; exact_mod_cast (show 2^2 ≤ 2^s from Nat.pow_le_pow_right (by decide) (by omega))
  have hHpos : 0 < H := by linarith
  have hPc : (P.card:ℝ)+1 ≤ H := by dsimp [H]; exact_mod_cast (show P.card+1 ≤ 2^s by omega)
  have hQc : (Q.card:ℝ) ≤ H := by dsimp [H]; exact_mod_cast (show Q.card ≤ 2^s by omega)
  have hR : ((r+1:ℕ):ℝ) ≤ H := by dsimp [r,H]; exact_mod_cast order_le s hs
  have he4 : (2:ℝ)^(4*s) = H^4 := by rw [Nat.mul_comm,pow_mul]
  have her : (2:ℝ)^r = H^4*2 := by simp [r,order,pow_succ,he4]
  have hej : (2:ℝ)^J = H^r*H^4 := by rw [show J = s*(r+4) by rfl,pow_mul,pow_add]
  have mainTerm := one_div_le_one_div_of_le (by positivity : 0<(P.card:ℝ)+1) hPc
  have e1 : ((P.card:ℝ)+1)^2/2^r ≤ 1/H^2 := by
    rw [her]
    calc
      _ ≤ H^2/(H^4*2) := by gcongr
      _ ≤ _ := by field_simp; nlinarith [sq_nonneg (H^2)]
  have e2 : (r+1:ℕ)*((P.card:ℝ)+1)^r*(1/2:ℝ)^J ≤ 1/H^3 := by
    calc
      _ ≤ H*H^r*(1/2:ℝ)^J := by gcongr
      _ = _ := by rw [div_pow,one_pow,hej]; field_simp
  have e3 : (Q.card:ℝ)*(1/2:ℝ)^(4*s) ≤ 1/H^3 := by
    calc
      _ ≤ H*(1/2:ℝ)^(4*s) := by gcongr
      _ = _ := by rw [div_pow,one_pow,he4]; field_simp
  have strict : 1/H^2 + 1/H^3 + 1/H^3 < 1/H := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ H-4 by linarith) (show 0 ≤ H+3 by linarith)]
  linarith

end
end DigitPermutation

end

/- The product of the current and omitted values has few distinct prime factors compared with its number of digits. This supplies the required smaller common neighbour. -/
section
open Finset OMA.S_oeis_a353904

namespace DigitPermutation

private theorem count_primes {x t L n : ℕ} (ht : 0 < t) (htx : t ≤ x)
    (hx : x < 10^(L+2)) (hL : L < 2^(n+1)) : (x*t).primeFactors.card+1 ≤ 2^(n+6) := by
  let m := x*t
  have hm : 0 < m := Nat.mul_pos (ht.trans_le htx) ht
  have lower : 2^m.primeFactors.card ≤ m := calc
    _ = ∏ _p ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod' (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
    _ ≤ m := Nat.le_of_dvd hm m.prod_primeFactors_dvd
  have upper : m < 2^(8*(L+2)) := calc
    m ≤ x*x := Nat.mul_le_mul_left x htx
    _ < 10^(L+2)*10^(L+2) := Nat.mul_lt_mul_of_lt_of_le hx hx.le (by positivity)
    _ ≤ (2^4)^(L+2)*(2^4)^(L+2) := by gcongr <;> norm_num
    _ = 2^(8*(L+2)) := by rw [← pow_mul,← pow_add]; congr 1; omega
  have hc : m.primeFactors.card < 8*(L+2) := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h)) (lower.trans_lt upper)
  change m.primeFactors.card + 1 ≤ 2^(n+6)
  rw [pow_succ] at hL
  rw [pow_add]; norm_num; omega

theorem common_smaller : CommonSmaller := by
  intro t ht B
  obtain ⟨N,hN⟩ := enough_digits
  let K := max (B+1) (2^N)
  refine ⟨max t (10^(K+1)),?_⟩
  intro x hx
  have htx : t ≤ x := (le_max_left _ _).trans hx
  have hxpos := ht.trans_le htx
  have hklog := (Nat.le_log_iff_pow_le (by decide : 1 < 10) hxpos.ne').2
    ((le_max_right t (10^(K+1))).trans hx)
  let L := Nat.log 10 x - 1
  have hK : K ≤ L := by dsimp [L]; omega
  have hlog : Nat.log 10 x = L+1 := by dsimp [L]; omega
  have hB : B+1 ≤ L := (le_max_left _ _).trans hK
  let n := Nat.log 2 L
  have hn : N ≤ n := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : L ≠ 0)).2
    ((le_max_right _ _).trans hK)
  have hpow := Nat.pow_log_le_self 2 (by omega : L ≠ 0)
  obtain ⟨hn1,hn2⟩ := hN n hn
  have upper : x < 10^(L+2) := by simpa [hlog] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
  have hsz := count_primes ht htx upper (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L)
  obtain ⟨C,hC⟩ := decimal_cube x t L
  obtain ⟨w,hw,hcop⟩ := coprime_word L C 1 (x*t) (n+6) (Nat.mul_pos hxpos ht) (by omega)
    hsz (hn1.trans hpow) (hn2.trans hpow) (fun w hw => (hC w hw).2.2.1)
  obtain ⟨hlo,hhi,_,hdx,hdt⟩ := hC w hw
  have hh : 10^(L+1) ≤ x := hlog ▸ Nat.pow_log_le_self 10 hxpos.ne'
  exact ⟨sample C 1 w,(lt_of_lt_of_le (by omega : B < L) (Nat.lt_pow_self (by decide : 1 < 10)).le).trans_le hlo,
    hhi.trans_le hh, (hcop.coprime_dvd_right (dvd_mul_right x t)).symm, hdx,
    hcop.coprime_dvd_right (dvd_mul_left t x),hdt⟩

end DigitPermutation

end

theorem OMA.solution : type_of% @OMA.S_oeis_a353904.main := by
  exact DigitPermutation.exists_of_commonSmaller DigitPermutation.common_smaller
