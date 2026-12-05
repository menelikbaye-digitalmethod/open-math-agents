import OMAStatements.S_oeis_a356430

/-!
A proof of Scott R. Shannon's joint conjecture for OEIS A356430.
The formal statement is credited to Sudharsan Rajendiran. An independent earlier
proof of the permutation half is due to vidvudsc (repository maths, revision
04da99b, shannon-a356430-permutation, and Left to Solve reduction PR 106666).
The prime-frontier inequalities and the bounded, kernel-checked prefix below
establish the fixed-point classification.
-/

/- Core430 -/
namespace A430
open OMA.S_oeis_a356430

def admissible (f : ℕ → ℕ) (n v : ℕ) : Prop :=
  0 < v ∧ (∀ j < n+2, f j ≠ v) ∧ 1 < Nat.gcd v (f (n+1)).divisors.card

structure GoodSeq (f : ℕ → ℕ) : Prop where
  positive : ∀ i, 0 < f i
  injective : Function.Injective f
  step : ∀ n, IsLeast {v | admissible f n v} (f (n+2))

noncomputable def seq : ℕ → ℕ
  | 0 => 1
  | k+1 => (terms k).getD 0 0

theorem seq_next (k : ℕ) : seq (k+2) = next (terms k) := rfl

theorem terms_rev (k : ℕ) : (terms k).reverse = (List.range (k+2)).map seq := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.reverse_cons, ih, show k+1+2 = (k+2)+1 by omega,
      List.range_succ (n := k+2), List.map_append]
    rfl

theorem canonical_eq (i : ℕ) : a (i+1) = seq i := by
  simp only [a, terms_rev, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

private theorem unused_iff (k v : ℕ) :
    v ∉ terms k ↔ ∀ j < k+2, seq j ≠ v := by
  rw [← List.mem_reverse, terms_rev]
  simp


private theorem canonical_step (k : ℕ) (hy : 1 < seq (k+1)) :
    IsLeast {v | admissible seq k v} (seq (k+2)) := by
  have hh : (terms k).headD 0 = seq (k+1) := by cases k <;> rfl
  let d := (seq (k+1)).divisors.card
  have hd : 1 < d := by
    apply lt_of_lt_of_le (b := ({1, seq (k+1)} : Finset ℕ).card)
    · rw [Finset.card_pair (by omega)]
      decide
    · apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors_self _ (by omega)
  let t := ((terms k).sum + 1) * d
  have ht : (terms k).sum < t := by
    have := Nat.mul_le_mul_left ((terms k).sum + 1) (show 1 ≤ d by omega)
    simpa only [Nat.mul_one] using (show (terms k).sum < ((terms k).sum + 1) * d by omega)
  have hfree : t ∉ terms k := fun h => (Nat.not_le_of_gt ht) (List.le_sum_of_mem h)
  have hgc : 1 < t.gcd d := by rwa [Nat.gcd_eq_right (by exact dvd_mul_left d _ : d ∣ t)]
  have ex : ∃ v, admissible seq k v :=
    ⟨t, by omega, (unused_iff _ _).mp hfree, hgc⟩
  change IsLeast _ (next (terms k))
  unfold next
  rw [hh]
  have he : {v | 0 < v ∧ v ∉ terms k ∧ 1 < v.gcd (seq (k+1)).divisors.card} =
      {v | admissible seq k v} := by
    ext v
    simp [admissible, unused_iff]
  rw [he]
  exact isLeast_csInf ex

private theorem initial :
    (∀ i < 2, 0 < seq i) ∧ Set.InjOn seq (Set.Iio 2) := by
  constructor
  · intro i hi
    interval_cases i <;> decide
  · intro i hi j hj hij
    change i < 2 at hi
    change j < 2 at hj
    interval_cases i <;> interval_cases j <;> first | rfl | contradiction

private theorem prefix_info (k : ℕ) :
    (∀ i < k+2, 0 < seq i) ∧ Set.InjOn seq (Set.Iio (k+2)) := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    have hy : 1 < seq (k+1) := by
      have h0 := ih.1 (k+1) (by omega)
      have h1 : seq (k+1) ≠ 1 := by
        intro he
        have := @ih.2 (k+1) (by change k+1 < k+2;omega) 0 (by change 0 < k+2;omega) he
        omega
      omega
    have hs := (canonical_step k hy).1
    constructor
    · intro i hi
      by_cases h : i < k+2
      · exact ih.1 _ h
      · obtain rfl : i = k+2 := by omega
        exact hs.1
    · intro i hi j hj hij
      change i < k+1+2 at hi
      change j < k+1+2 at hj
      by_cases hi' : i < k+2
      · by_cases hj' : j < k+2
        · exact ih.2 hi' hj' hij
        · obtain rfl : j = k+2 := by omega
          exact (hs.2.1 _ hi' hij).elim
      · obtain rfl : i = k+2 := by omega
        by_contra! hn
        exact hs.2.1 _ (by omega) hij.symm

theorem canonical_good : GoodSeq seq := by
  constructor
  · intro i
    exact (prefix_info i).1 i (by omega)
  · intro i j he
    exact (prefix_info (i+j)).2 (by change i < i+j+2;omega) (by change j < i+j+2;omega) he
  · intro k
    have hi := prefix_info k
    have h0 := hi.1 (k+1) (by omega)
    have h1 : seq (k+1) ≠ 1 := by
      intro he
      have := @hi.2 (k+1) (by change k+1 < k+2;omega) 0 (by change 0 < k+2;omega) he
      omega
    exact canonical_step k (by omega)

end A430

namespace A430

theorem goes_large {f : ℕ → ℕ} (hf : GoodSeq f) (B : ℕ) : ∃ N, ∀ n ≥ N, B < f n := by
  obtain ⟨b, hb⟩ := ((Set.finite_Iic B).preimage hf.injective.injOn).bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra! h
  have := hb (show n ∈ f ⁻¹' Set.Iic B from h)
  omega


end A430

/- Perm430 -/
namespace A430
open OMA.S_oeis_a356430 Finset

theorem square_of_odd_count {n : ℕ} (hn : n ≠ 0) (hh : ¬ 2 ∣ n.divisors.card) :
    IsSquare n := by
  rw [Nat.card_divisors hn] at hh
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    have h : ¬ 2 ∣ n.factorization p + 1 := fun hx =>
      hh ((Nat.prime_two.prime.dvd_finsetProd_iff _).mpr ⟨p,hp,hx⟩)
    rw [even_iff_two_dvd]
    by_contra hh
    apply h
    omega
  rw [← Nat.prod_factorization_pow_eq_self hn]
  exact Finset.isSquare_prod _ fun p hp => (he p (by simpa using hp)).isSquare_pow _

private theorem common {p x y : ℕ} (hp : p.Prime) (hpos : 0 < x) (hx : p ∣ x) (hy : p ∣ y) :
    1 < x.gcd y := hp.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private theorem max_prefix {f : ℕ → ℕ} {N i : ℕ} (h : i < N) :
    f i ≤ ∑ j ∈ range N, f j := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)

private theorem missing_gate {f : ℕ → ℕ} (hf : GoodSeq f) {m : ℕ} (hm : 0 < m)
    (miss : ∀ j, f j ≠ m) :
    ∃ N, ∀ i ≥ N, ¬ 1 < m.gcd (f i).divisors.card := by
  obtain ⟨K,hK⟩ := goes_large hf m
  refine ⟨K+1, fun i hi hg => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hle := (hf.step k).2 (show admissible f k m from ⟨hm,fun j _ => miss j,hg⟩)
  exact (Nat.not_le_of_gt (hK (k+2) (by omega))) hle

private theorem prime_seen {f : ℕ → ℕ} (hf : GoodSeq f) {k p : ℕ} (hp : p.Prime)
    (hg : p ∣ (f (k+1)).divisors.card) (hy : p ∣ f (k+2)) : ∃ j, f j = p := by
  by_contra! h
  have hle := (hf.step k).2 (show admissible f k p from
    ⟨hp.pos,fun j _ => h j,common hp hp.pos (dvd_refl _) hg⟩)
  exact h _ (le_antisymm hle (Nat.le_of_dvd (hf.positive _) hy))

private theorem evens_hit {f : ℕ → ℕ} (hf : GoodSeq f) {m : ℕ} (hm : 0 < m)
    (he : 2 ∣ m) : ∃ j, f j = m := by
  by_contra! miss
  obtain ⟨N,hN⟩ := missing_gate hf hm miss
  have hs (i : ℕ) (hi : N ≤ i) : IsSquare (f i) :=
    square_of_odd_count (hf.positive _).ne' (fun h => hN i hi (common Nat.prime_two hm he h))
  let B := ∑ j ∈ range N,f j
  let u := (B+1).factorial * (B+1)
  have hu : B < u := by
    have := Nat.mul_le_mul_right (B+1) (Nat.factorial_pos (B+1))
    simpa [u] using (show B < (B+1).factorial * (B+1) by omega)
  let v := u*(u+1)
  have hv : B < v := by dsimp [v]; nlinarith
  have hns : ¬ IsSquare v := by
    rintro ⟨x,hx⟩
    change u*(u+1) = x*x at hx
    rcases le_or_gt x u with h | h
    · nlinarith [Nat.mul_self_le_mul_self h]
    · nlinarith [Nat.mul_self_le_mul_self (show u+1 ≤ x by omega)]
  have vm (i : ℕ) : f i ≠ v := by
    intro hi
    by_cases hk : i < N
    · have hb : f i ≤ B := max_prefix hk
      omega
    · exact hns (hi ▸ hs i (by omega))
  obtain ⟨K,hK⟩ := missing_gate hf (show 0 < v by omega) vm
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (show (f (K+2)).gcd (f (K+1)).divisors.card ≠ 1
    from ne_of_gt (hf.step K).1.2.2)
  have hp1 := hg.trans (Nat.gcd_dvd_left ..)
  have hp2 := hg.trans (Nat.gcd_dvd_right ..)
  obtain ⟨j,hj⟩ := prime_seen hf hp hp2 hp1
  have hjN : j < N := by
    by_contra! h
    exact hp.prime.not_isSquare (hj ▸ hs j h)
  have hpB : p ≤ B := hj ▸ max_prefix hjN
  have hdu : p ∣ u := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos (by omega : p ≤ B+1)) _
  exact hK (K+1) (by omega) (common hp (by omega) (dvd_mul_of_dvd_left hdu _) hp2)

theorem covers {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0 = 1) (m : ℕ) (hm : 0 < m) :
    ∃ i, f i = m := by
  by_cases hh : m = 1
  · exact ⟨0,h0.trans hh.symm⟩
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hh
  by_contra! miss
  obtain ⟨N,hN⟩ := missing_gate hf hm miss
  let B := ∑ j ∈ range N, f j
  let e := (B+2)*p - 1
  have hmul := Nat.mul_le_mul_left (B+2) hp.one_lt.le
  have he : B < e := by dsimp [e]; omega
  have heq : e+1 = (B+2)*p := by dsimp [e]; omega
  have ht := evens_hit hf (m := 2^e) (by positivity)
    (dvd_pow_self 2 (by omega : e ≠ 0))
  obtain ⟨i,hi⟩ := ht
  have hiN : N ≤ i := by
    by_contra! hh
    have hb : f i ≤ B := max_prefix hh
    have := e.lt_two_pow_self
    omega
  have hcnt : (f i).divisors.card = e+1 := by simp [hi,Nat.divisors_prime_pow Nat.prime_two]
  exact hN i hiN (common hp hm hpm (by rw [hcnt,heq]; exact dvd_mul_left ..))

theorem permutation : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  constructor
  · intro n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by change 1 ≤ n at hn;omega : n ≠ 0)
    exact (canonical_eq i).symm ▸ canonical_good.positive i
  constructor
  · intro m hm n hn he
    change 1 ≤ m at hm
    change 1 ≤ n at hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [canonical_eq,canonical_eq] at he
    exact congrArg Nat.succ (canonical_good.injective he)
  · intro m hm
    obtain ⟨i,hi⟩ := covers canonical_good rfl m hm
    exact ⟨i+1,by change 1 ≤ i+1;omega,(canonical_eq i).trans hi⟩

end A430

/- Front430 -/
namespace A430
open Finset

def seen (f : ℕ → ℕ) (t : ℕ) : Finset ℕ := (range t).image f

theorem mem_seen_iff {f : ℕ → ℕ} {t v : ℕ} :
    v ∈ seen f t ↔ ∃ i < t, f i = v := by simp [seen]

theorem seen_card {f : ℕ → ℕ} (hf : GoodSeq f) (t : ℕ) : (seen f t).card = t := by
  simp [seen,card_image_of_injective _ hf.injective]

theorem seen_mono {f : ℕ → ℕ} {t u : ℕ} (h : t ≤ u) : seen f t ⊆ seen f u :=
  image_subset_image (range_mono h)

noncomputable def front (f : ℕ → ℕ) (t p : ℕ) : ℕ :=
  sInf {v | 0 < v ∧ p ∣ v ∧ v ∉ seen f t}

theorem front_spec (f : ℕ → ℕ) (t : ℕ) {p : ℕ} (hp : 0 < p) :
    IsLeast {v | 0 < v ∧ p ∣ v ∧ v ∉ seen f t} (front f t p) := by
  apply isLeast_csInf
  let S := seen f t
  let k := S.sum id + 1
  refine ⟨p*k, Nat.mul_pos hp (Nat.succ_pos _),dvd_mul_right .., ?_⟩
  intro h
  have hle : p*k ≤ S.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h
  have := Nat.mul_le_mul_right k hp
  dsimp [k] at *
  omega

theorem earlier_multiple {f : ℕ → ℕ} {t p v : ℕ} (hp : 0 < p) (hv : 0 < v)
    (hd : p ∣ v) (hlt : v < front f t p) : v ∈ seen f t := by
  by_contra h
  exact (Nat.not_le_of_gt hlt) ((front_spec f t hp).2 ⟨hv,hd,h⟩)

theorem front_mono {f : ℕ → ℕ} {t u p : ℕ} (hp : 0 < p) (h : t ≤ u) :
    front f t p ≤ front f u p := by
  obtain ⟨hpos,hd,hnew⟩ := (front_spec f u hp).1
  exact (front_spec f t hp).2 ⟨hpos,hd,fun hs => hnew (seen_mono h hs)⟩

theorem output_le_front {f : ℕ → ℕ} (hf : GoodSeq f) {k p : ℕ}
    (hp : p.Prime) (hd : p ∣ (f (k+1)).divisors.card) :
    f (k+2) ≤ front f (k+2) p := by
  obtain ⟨hv,hm,hn⟩ := (front_spec f (k+2) hp.pos).1
  apply (hf.step k).2
  refine ⟨hv,fun j hj he => hn (mem_seen_iff.mpr ⟨j,hj,he⟩),?_⟩
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd hm hd))

theorem output_eq_front {f : ℕ → ℕ} (hf : GoodSeq f) {k p : ℕ}
    (hp : p.Prime) (hd : p ∣ (f (k+1)).divisors.card) (hy : p ∣ f (k+2)) :
    f (k+2) = front f (k+2) p := by
  apply le_antisymm (output_le_front hf hp hd)
  apply (front_spec f (k+2) hp.pos).2
  refine ⟨hf.positive _,hy,?_⟩
  rintro hs
  obtain ⟨i,hi,he⟩ := mem_seen_iff.mp hs
  have := hf.injective he
  omega

theorem control_exists {f : ℕ → ℕ} (hf : GoodSeq f) (k : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (f (k+1)).divisors.card ∧ p ∣ f (k+2) ∧
      f (k+2) = front f (k+2) p := by
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (ne_of_gt (hf.step k).1.2.2)
  have h1 := hg.trans (Nat.gcd_dvd_right ..)
  have h2 := hg.trans (Nat.gcd_dvd_left ..)
  exact ⟨p,hp,h1,h2,output_eq_front hf hp h1 h2⟩

theorem control_passed {f : ℕ → ℕ} (hf : GoodSeq f) {t k p : ℕ} (hk : k+2 < t)
    (hp : p.Prime) (hd : p ∣ (f (k+1)).divisors.card) (hy : p ∣ f (k+2)) :
    f (k+2) < front f t p := by
  have he := output_eq_front hf hp hd hy
  have hm := front_mono (f := f) hp.pos hk.le
  apply lt_of_le_of_ne (he ▸ hm)
  intro hv
  exact (front_spec f t hp.pos).1.2.2 (mem_seen_iff.mpr ⟨k+2,hk,hv⟩)

def peak (f : ℕ → ℕ) (t : ℕ) : ℕ := (seen f t).sup id

theorem val_le_peak {f : ℕ → ℕ} {t i : ℕ} (hi : i < t) :
    f i ≤ peak f t := le_sup (f := id) (mem_seen_iff.mpr ⟨i,hi,rfl⟩)

theorem peak_attained {f : ℕ → ℕ} {t : ℕ} (ht : 0 < t) :
    ∃ i < t, f i = peak f t := by
  have hn : (seen f t).Nonempty := ⟨f 0,mem_seen_iff.mpr ⟨0,ht,rfl⟩⟩
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup (s := seen f t) hn id
  obtain ⟨i,hi,hh⟩ := mem_seen_iff.mp hx
  exact ⟨i,hi,hh.trans he.symm⟩

theorem time_le_peak {f : ℕ → ℕ} (hf : GoodSeq f) (t : ℕ) : t ≤ peak f t := by
  have h : seen f t ⊆ Icc 1 (peak f t) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_seen_iff.mp hv
    exact mem_Icc.mpr ⟨hf.positive i,val_le_peak hi⟩
  simpa [seen_card hf,Nat.card_Icc] using card_le_card h

end A430

/- Accounting430 -/
namespace A430
open Finset

theorem count_outputs_le {f : ℕ → ℕ} (hf : GoodSeq f) {t : ℕ} {U A : Finset ℕ}
    (hu : U ⊆ seen f t) (h0 : f 0 ∉ U) (h1 : f 1 ∉ U)
    (hs : ∀ k, k+2 < t → f (k+2) ∈ U → f (k+1) ∈ A) : U.card ≤ A.card := by
  let J := (range (t-2)).filter (fun k => f (k+2) ∈ U)
  have hin : U ⊆ J.image (fun k => f (k+2)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_seen_iff.mp (hu hx)
    have hh : i ≠ 0 ∧ i ≠ 1 := ⟨fun h => h0 (h ▸ hx),fun h => h1 (h ▸ hx)⟩
    refine mem_image.mpr ⟨i-2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩ <;>
      simpa only [show i-2+2 = i by omega]
  have hout : J.image (fun k => f (k+1)) ⊆ A := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    obtain ⟨hlt,hv⟩ := mem_filter.mp hk
    exact hs k (by have := mem_range.mp hlt; omega) hv
  have inj : Function.Injective (fun k => f (k+1)) := by
    intro k j h
    have := hf.injective h
    omega
  calc
    U.card ≤ _ := card_le_card hin
    _ ≤ J.card := card_image_le
    _ = _ := (card_image_of_injective J inj).symm
    _ ≤ _ := card_le_card hout

theorem front_le_mul (f : ℕ → ℕ) (hf : GoodSeq f) (t : ℕ) {p : ℕ} (hp : 0 < p) :
    front f t p ≤ p*(t+1) := by
  by_contra! h
  let I := Icc 1 (t+1)
  have hs : I.image (p*·) ⊆ seen f t := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact earlier_multiple hp (Nat.mul_pos hp h1) (dvd_mul_right ..)
      ((Nat.mul_le_mul_left _ h2).trans_lt h)
  have hcard := card_le_card hs
  rw [card_image_of_injective _ (fun i j he => Nat.eq_of_mul_eq_mul_left hp he),
    seen_card hf] at hcard
  simp [I,Nat.card_Icc] at hcard

theorem front_le_peak_add (f : ℕ → ℕ) (t : ℕ) {p : ℕ} (hp : 0 < p) :
    front f t p ≤ peak f t + p := by
  let M := peak f t
  let x := p*(M/p+1)
  have hlo : M < x := Nat.lt_mul_div_succ _ hp
  have hhi : x ≤ M+p := by
    have := Nat.mul_div_le M p
    dsimp [x]
    rw [Nat.mul_add]
    omega
  apply (le_trans · hhi)
  apply (front_spec f t hp).2
  refine ⟨by omega,dvd_mul_right ..,?_⟩
  rintro hx
  obtain ⟨i,hi,he⟩ := mem_seen_iff.mp hx
  have hb : f i ≤ M := val_le_peak hi
  omega

def squaresUpTo (M : ℕ) : Finset ℕ := (Icc 1 M.sqrt).image (fun x => x*x)

theorem mem_squaresUpTo {x M : ℕ} (hx : 0 < x) (hm : x ≤ M) (hs : IsSquare x) :
    x ∈ squaresUpTo M := by
  obtain ⟨y,rfl⟩ := hs
  refine mem_image.mpr ⟨y,mem_Icc.mpr ⟨by by_contra! h; interval_cases y; simp at hx,?_⟩,rfl⟩
  exact (Nat.le_sqrt).mpr hm

theorem squares_count (M : ℕ) : (squaresUpTo M).card ≤ M.sqrt := by
  simpa [squaresUpTo,Nat.card_Icc] using (card_image_le (s := Icc 1 M.sqrt) (f := fun x => x*x))

theorem peak_mono {f : ℕ → ℕ} {s t : ℕ} (h : s ≤ t) : peak f s ≤ peak f t :=
  Finset.sup_mono (seen_mono h)

end A430

/- Rough430 -/
namespace A430
open Finset

def rough (P : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun x => ∀ q ∈ P, ¬ q ∣ x

def density (P : Finset ℕ) : ℚ := ∏ q ∈ P, (1 - 1 / (q : ℚ))

theorem rough_mem {P : Finset ℕ} {X x : ℕ} :
    x ∈ rough P X ↔ 0 < x ∧ x ≤ X ∧ ∀ q ∈ P, ¬ q ∣ x := by
  simp only [rough,mem_filter,mem_Icc]
  tauto

theorem rough_recur {P : Finset ℕ} {p X : ℕ} (hp : p.Prime) (hn : p ∉ P)
    (hP : ∀ q ∈ P, q.Prime) :
    (rough (insert p P) X).card + (rough P (X/p)).card = (rough P X).card := by
  let kill := (rough P (X/p)).image (p * ·)
  have mult {q k : ℕ} (hq : q ∈ P) : q ∣ p*k ↔ q ∣ k := by
    have hu : ¬ q ∣ p := by
      intro h
      have he := (Nat.dvd_prime hp).mp h
      rcases he with h | h
      · exact (hP q hq).ne_one h
      · exact hn (h ▸ hq)
    exact ⟨fun h => ((hP q hq).dvd_mul.mp h).resolve_left hu, fun h => dvd_mul_of_dvd_right h _⟩
  have hk : ∀ x, x ∈ kill ↔ x ∈ rough P X ∧ p ∣ x := by
    intro x
    simp only [kill,mem_image,rough_mem]
    constructor
    · rintro ⟨k,⟨hk,hx,hh⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hp.pos hk,(by simpa only [Nat.mul_comm p k] using (Nat.le_div_iff_mul_le hp.pos).mp hx),fun q hq h => hh _ hq ((mult hq).mp h)⟩,dvd_mul_right ..⟩
    · rintro ⟨⟨hx,hb,hh⟩,k,rfl⟩
      refine ⟨k,⟨Nat.pos_of_mul_pos_left hx, (Nat.le_div_iff_mul_le hp.pos).mpr ?_,
        fun q hq h => hh _ hq ((mult hq).mpr h)⟩,rfl⟩
      rwa [Nat.mul_comm]
  have eqs : rough (insert p P) X = rough P X \ kill := by
    ext x
    simp only [mem_sdiff,hk,rough_mem,mem_insert,forall_eq_or_imp]
    tauto
  rw [eqs]
  have hcard : kill.card = (rough P (X/p)).card :=
    card_image_of_injective _ (fun i j he => Nat.eq_of_mul_eq_mul_left hp.pos he)
  rw [←hcard]
  exact card_sdiff_add_card_eq_card (fun x hx => ((hk x).mp hx).1)

theorem density_bounds {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    0 ≤ density P ∧ density P ≤ 1 := by
  have h (q : ℕ) (hq : q ∈ P) : 0 ≤ (1 - 1/(q : ℚ)) ∧ (1 - 1/(q : ℚ)) ≤ 1 := by
    have hq' : (1:ℚ) ≤ q := by exact_mod_cast (hP q hq).pos
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by linarith)]
      linarith
    · have : 0 ≤ 1/(q:ℚ) := by positivity
      linarith
  exact ⟨prod_nonneg (fun q hq => (h q hq).1),prod_le_one (fun q hq => (h q hq).1) (fun q hq => (h q hq).2)⟩

theorem sieve_error (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (X : ℕ) :
    |((rough P X).card : ℚ) - X * density P| ≤ (2:ℚ)^P.card - 1 := by
  induction P using Finset.induction_on generalizing X with
  | empty => simp [rough,density,Nat.card_Icc]
  | @insert p P hp ih =>
    have hsub q (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hprime := hP p (mem_insert_self ..)
    have ha := abs_le.mp (ih hsub X)
    have hb := abs_le.mp (ih hsub (X/p))
    have hc : ((rough (insert p P) X).card : ℚ) + (rough P (X/p)).card = (rough P X).card := by
      exact_mod_cast rough_recur hprime hp hsub
    have hd := density_bounds hsub
    have hp' : (0:ℚ) < p := by exact_mod_cast hprime.pos
    have hlow : ((X/p : ℕ) : ℚ) ≤ X/(p:ℚ) := by
      apply (le_div_iff₀ hp').mpr
      exact_mod_cast Nat.div_mul_le_self X p
    have hup : X/(p:ℚ) ≤ ((X/p : ℕ) : ℚ) + 1 := by
      apply (div_le_iff₀ hp').mpr
      exact_mod_cast (Nat.lt_mul_div_succ X hprime.pos).le.trans_eq (Nat.mul_comm ..)
    have hd' : density (insert p P) = (1 - 1/(p : ℚ))*density P := by
      simp [density,hp]
    rw [hd',card_insert_of_notMem hp,pow_succ,abs_le]
    have hdiff : X * ((1 - 1/(p : ℚ))*density P) =
        X*density P - (X/(p:ℚ))*density P := by ring
    rw [hdiff]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hlow) hd.1,
      mul_nonneg (sub_nonneg.mpr hup) hd.1]
end A430

/- High430 -/
namespace A430
open Finset

noncomputable def highGates (M b : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 M).filter fun x => ∃ p, p.Prime ∧ b ≤ p ∧ p ∣ x.divisors.card

def singleGate (M p : ℕ) : Finset ℕ :=
  (Icc 1 M).filter fun x => p ∣ x.divisors.card

theorem mem_highGates {M b x : ℕ} :
    x ∈ highGates M b ↔ (1 ≤ x ∧ x ≤ M) ∧ ∃ p, p.Prime ∧ b ≤ p ∧ p ∣ x.divisors.card := by
  classical
  simp [highGates]

/-- A prime dividing the number of divisors divides a valuation plus one. -/
theorem gate_valuation {x p : ℕ} (hx : 0 < x) (hp : p.Prime) (hd : p ∣ x.divisors.card) :
    ∃ q, q.Prime ∧ q ≤ x ∧ p ∣ x.factorization q + 1 := by
  rw [Nat.card_divisors hx.ne'] at hd
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.le_of_mem_primeFactors hq, h⟩

theorem gate_power {x p : ℕ} (hx : 0 < x) (hp : p.Prime) (hd : p ∣ x.divisors.card) :
    ∃ q, q.Prime ∧ q ≤ x ∧ q^(p-1) ∣ x := by
  obtain ⟨q,hq,hl,h⟩ := gate_valuation hx hp hd
  exact ⟨q,hq,hl,(hq.pow_dvd_iff_le_factorization hx.ne').mpr (by
    have := Nat.le_of_dvd (Nat.succ_pos _) h
    omega)⟩

def multi (M d : ℕ) := ((range (M+1)).filter fun x => x ≠ 0 ∧ d ∣ x)

@[simp] theorem mem_multi {M d x : ℕ} : x ∈ multi M d ↔ x ≤ M ∧ x ≠ 0 ∧ d ∣ x := by
  simp [multi]

theorem multi_card (M d : ℕ) : (multi M d).card = M / d := Nat.card_multiples' M d

theorem multi_bound (M d : ℕ) : ((multi M d).card : ℚ) ≤ (M:ℚ) / d := by
  rw [multi_card]
  exact Nat.cast_div_le

/-- The positive integers bounded by M which have exact q-adic valuation e when q is prime. -/
def exactMult (M q e : ℕ) := multi M (q^e) \ multi M (q^(e+1))

theorem mem_exactMult {M x q e : ℕ} (hx : 0 < x) (hM : x ≤ M) (hq : q.Prime)
    (h : x.factorization q = e) : x ∈ exactMult M q e := by
  simp only [exactMult, mem_sdiff, mem_multi, hq.pow_dvd_iff_le_factorization hx.ne', h]
  omega

theorem exactMult_bound {M q e : ℕ} (hq : 0 < q) :
    ((exactMult M q e).card : ℚ) ≤ (M : ℚ) * ((q:ℚ)-1) / q^(e+1) + 1 := by
  have hsub : multi M (q^(e+1)) ⊆ multi M (q^e) := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_multi.mp hx
    exact mem_multi.mpr ⟨h1,h2,dvd_trans (pow_dvd_pow q (by omega)) h3⟩
  have hc := card_sdiff_add_card_eq_card hsub
  change (exactMult M q e).card + _ = _ at hc
  have hc' : ((exactMult M q e).card:ℚ) + (multi M (q^(e+1))).card =
      (multi M (q^e)).card := by exact_mod_cast hc
  have hn : 0 < (q:ℚ) := by exact_mod_cast hq
  have hl : (M:ℚ) / q^(e+1) < (multi M (q^(e+1))).card + 1 := by
    rw [multi_card, div_lt_iff₀ (pow_pos hn _)]
    exact_mod_cast (Nat.lt_mul_div_succ M (pow_pos hq (e+1))).trans_eq (Nat.mul_comm ..)
  have hu := multi_bound M (q^e)
  push_cast at hu
  have id : (M:ℚ) / q^e - M/q^(e+1) = M*(q-1)/q^(e+1) := by
    rw [pow_succ]
    field_simp
  linarith

def tailPowers (M A e : ℕ) := (Icc A M).biUnion fun q => multi M (q^e)

theorem mem_tailPowers {M A e x q : ℕ} (hx : 0 < x) (hM : x ≤ M) (hq : A ≤ q)
    (hqx : q ≤ x) (hd : q^e ∣ x) : x ∈ tailPowers M A e :=
  mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq,hqx.trans hM⟩, mem_multi.mpr ⟨hM,hx.ne',hd⟩⟩

theorem card_union_q (s t : Finset ℕ) : ((s ∪ t).card : ℚ) ≤ s.card + t.card := by
  exact_mod_cast card_union_le s t

end A430

namespace A430
open Finset

/-- Bernoulli’s inequality bounds a reciprocal power by a telescoping difference. -/
private theorem reciprocal_step {x : ℚ} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    1/(x+1)^(d+1) ≤ (1/x^d - 1/(x+1)^d)/d := by
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  have hx' : 0 < x+1 := by linarith
  have hb := one_add_mul_le_pow (show -(2:ℚ) ≤ 1/x by linarith [show 0 ≤ 1/x by positivity]) d
  have hbase : 1+1/x = (x+1)/x := by field_simp
  rw [hbase, div_pow] at hb
  have h1 : 1 + (d:ℚ)/(x+1) ≤ (x+1)^d / x^d := by
    calc
      _ ≤ 1 + (d:ℚ)/x := by gcongr; linarith
      _ ≤ _ := by simpa [div_eq_mul_inv] using hb
  rw [pow_succ]
  field_simp [hx.ne',hx'.ne',hd'.ne'] at h1 ⊢
  linarith

private theorem reciprocal_strip (A d T : ℕ) (hA : 0 < A) (hd : 0 < d) :
    (∑ i ∈ range T, 1/((A:ℚ)+i+1)^(d+1)) ≤
      (1/(A:ℚ)^d - 1/((A:ℚ)+T)^d)/d := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have h := reciprocal_step (x := (A:ℚ)+n) (by positivity) hd
    rw [←add_assoc (A:ℚ) n 1]
    apply (add_le_add ih h).trans
    ring_nf
    exact le_rfl

theorem reciprocal_tail (A d T : ℕ) (hA : 0 < A) (hd : 0 < d) :
    (∑ i ∈ range T, 1/((A:ℚ)+i)^(d+1)) ≤ 1/(A:ℚ)^(d+1)+1/((d:ℚ)*A^d) := by
  cases T with
  | zero => simp; positivity
  | succ n =>
    rw [sum_range_succ']
    push_cast
    simp only [add_zero]
    have h := reciprocal_strip A d n hA hd
    simp_rw [← add_assoc] 
    have he : 0 ≤ (1/((A:ℚ)+n)^d)/(d:ℚ) := by positivity
    grw [h]
    linear_combination he

end A430

namespace A430
open Finset

theorem multi_scaled (M q e r : ℕ) (hq : 2 ≤ q) :
    (2:ℚ)^r * (multi M (q^(e+r))).card ≤ (M:ℚ)/q^e := by
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have qpos : 0 < (q:ℚ) := by linarith
  have h := multi_bound M (q^(e+r))
  push_cast at h
  calc
    _ ≤ (q:ℚ)^r * ((M:ℚ)/q^(e+r)) := by gcongr
    _ = _ := by rw [pow_add]; field_simp

/-- Removing r factors from the denominator costs at most 2⁻ʳ for every base q ≥ 2. -/
theorem tail_scaled (M A d r : ℕ) (hA : 2 ≤ A) (hd : 0 < d) :
    (2:ℚ)^r * (tailPowers M A (d+1+r)).card ≤
    (M:ℚ) * (1/(A:ℚ)^(d+1) + 1/((d:ℚ)*A^d)) := by
  have hc : ((tailPowers M A (d+1+r)).card : ℚ) ≤
      ∑ q ∈ Icc A M, ((multi M (q^(d+1+r))).card : ℚ) := by
    exact_mod_cast (card_biUnion_le : (tailPowers M A (d+1+r)).card ≤ _)
  have hseries : (∑ q ∈ Icc A M, 1/(q:ℚ)^(d+1)) ≤
      1/(A:ℚ)^(d+1) + 1/((d:ℚ)*A^d) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using
      reciprocal_tail A d (M+1-A) (by omega) hd
  calc
    _ ≤ (2:ℚ)^r * ∑ q ∈ Icc A M, ((multi M (q^(d+1+r))).card : ℚ) := by gcongr
    _ = ∑ q ∈ Icc A M, (2:ℚ)^r * (multi M (q^(d+1+r))).card := by rw [mul_sum]
    _ ≤ ∑ q ∈ Icc A M, ((M:ℚ)/q^(d+1)) := sum_le_sum fun q hq =>
        multi_scaled M q (d+1) r (hA.trans (mem_Icc.mp hq).1)
    _ = (M:ℚ)*(∑ q ∈ Icc A M, 1/(q:ℚ)^(d+1)) := by rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr

theorem tail_bound (M A d : ℕ) (hA : 2 ≤ A) (hd : 0 < d) :
    ((tailPowers M A (d+1)).card:ℚ) ≤ (M:ℚ) * (1/(A:ℚ)^(d+1) + 1/((d:ℚ)*A^d)) := by
  simpa using tail_scaled M A d 0 hA hd

end A430

namespace A430
open Finset

/-- Isolating the base 2 gives a sharp enough bound at exponent 10. -/
theorem high11_scaled (M b : ℕ) (hb : 11 ≤ b) :
    (2:ℚ)^(b-11) * (highGates M b).card ≤ (M:ℚ)/1000 := by
  let r := b-11
  have sub : highGates M b ⊆ multi M (2^(10+r)) ∪ tailPowers M 3 (10+r) := by
    intro x hx
    obtain ⟨⟨hx,hM⟩,p,hp,hb',hpd⟩ := mem_highGates.mp hx
    obtain ⟨q,hq,hqx,h⟩ := gate_power hx hp hpd
    have hd := dvd_trans (pow_dvd_pow q (show 10+r ≤ p-1 by dsimp [r];omega)) h
    by_cases he : q = 2
    · subst q
      exact mem_union_left _ (mem_multi.mpr ⟨hM,by omega,hd⟩)
    · exact mem_union_right _ (mem_tailPowers hx hM (by have := hq.two_le;omega) hqx hd)
  have hu : ((highGates M b).card : ℚ) ≤
      (multi M (2^(10+r))).card + (tailPowers M 3 (10+r)).card :=
    (by exact_mod_cast card_le_card sub : ((highGates M b).card:ℚ) ≤ _).trans (card_union_q _ _)
  have h1 := multi_scaled M 2 10 r (by decide)
  have h2 := tail_scaled M 3 9 r (by decide) (by decide)
  norm_num at h1 h2
  change (2:ℚ)^r * (highGates M b).card ≤ _
  have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ (2:ℚ)^r by positivity)
  linarith [show (0:ℚ) ≤ M by positivity]

theorem high11_bound (M : ℕ) : ((highGates M 11).card : ℚ) ≤ (M:ℚ)/1000 := by
  simpa using high11_scaled M 11 (by decide)

theorem high5_bound (M : ℕ) : ((highGates M 5).card : ℚ) ≤ 5*(M:ℚ)/48 := by
  have sub : highGates M 5 ⊆ tailPowers M 2 4 := by
    intro x hx
    obtain ⟨⟨hx,hM⟩,p,hp,hp5,hpd⟩ := mem_highGates.mp hx
    obtain ⟨q,hq,hqx,h⟩ := gate_power hx hp hpd
    exact mem_tailPowers hx hM hq.two_le hqx (dvd_trans (pow_dvd_pow q (by omega)) h)
  have h := tail_bound M 2 3 (by decide) (by decide)
  norm_num at h
  have hc : ((highGates M 5).card:ℚ) ≤ (tailPowers M 2 4).card := by exact_mod_cast card_le_card sub
  linarith

private theorem gate7_exp {p e : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hh : p ∣ e+1) :
    e = 6 ∨ 10 ≤ e := by
  have hl := Nat.le_of_dvd (Nat.succ_pos e) hh
  by_contra! hn
  have hp' : p ≤ 10 := by omega
  interval_cases p <;> norm_num at hp
  omega

private abbrev multPow (M q e : ℕ) := multi M (q^e)

/-- For the primes 2 and 3, count valuation 6 exactly and bound valuations at least 10 together. -/
theorem high7_bound (M : ℕ) : ((highGates M 7).card : ℚ) ≤ 99*(M:ℚ)/10000+2 := by
  let s0 := exactMult M 2 6
  let s1 := multPow M 2 10
  let s2 := exactMult M 3 6
  let s3 := multPow M 3 10
  let s4 := tailPowers M 5 6
  have sub : highGates M 7 ⊆ s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 := by
    intro x hx
    obtain ⟨⟨hx,hM⟩,p,hp,hp7,hpd⟩ := mem_highGates.mp hx
    obtain ⟨q,hq,hqx,hd⟩ := gate_valuation hx hp hpd
    have cut := gate7_exp hp hp7 hd
    have hd6 : q^6 ∣ x := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    simp only [mem_union]
    by_cases hq2 : q=2
    · subst q
      rcases cut with he|he
      · have : x ∈ s0 := mem_exactMult hx hM hq he
        exact (Or.inl (Or.inl (Or.inl (Or.inl this))))
      · have : x ∈ s1 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr he⟩
        exact (Or.inl (Or.inl (Or.inl (Or.inr this))))
    by_cases hq3 : q=3
    · subst q
      rcases cut with he|he
      · have : x ∈ s2 := mem_exactMult hx hM hq he
        exact (Or.inl (Or.inl (Or.inr this)))
      · have : x ∈ s3 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr he⟩
        exact (Or.inl (Or.inr this))
    have hq5 : 5 ≤ q := by
      by_contra! h
      interval_cases q <;> norm_num at hq <;> contradiction
    have : x ∈ s4 := mem_tailPowers hx hM hq5 hqx hd6
    exact (Or.inr this)
  have hc : ((highGates M 7).card:ℚ) ≤ (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4).card := by exact_mod_cast card_le_card sub
  have u1 := card_union_q (s0) s1
  have u2 := card_union_q (s0 ∪ s1) s2
  have u3 := card_union_q (s0 ∪ s1 ∪ s2) s3
  have u4 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3) s4
  have h0 := exactMult_bound (M := M) (q := 2) (e := 6) (by decide)
  change ((s0).card:ℚ) ≤ _ at h0
  norm_num at h0
  have h1 := multi_bound M (2^10)
  change ((s1).card:ℚ) ≤ _ at h1
  norm_num at h1
  have h2 := exactMult_bound (M := M) (q := 3) (e := 6) (by decide)
  change ((s2).card:ℚ) ≤ _ at h2
  norm_num at h2
  have h3 := multi_bound M (3^10)
  change ((s3).card:ℚ) ≤ _ at h3
  norm_num at h3
  have h4 := tail_bound M 5 5 (by decide) (by decide)
  change ((s4).card:ℚ) ≤ _ at h4
  norm_num at h4
  linarith [show (0:ℚ) ≤ M by positivity]

set_option maxHeartbeats 700000 in
/-- A predecessor offering the prime 5 has some prime valuation congruent to 4 modulo 5. -/
theorem single5_bound (M : ℕ) : ((singleGate M 5).card : ℚ) ≤ 17*(M:ℚ)/400+5 := by
  let s0 := exactMult M 2 4
  let s1 := exactMult M 2 9
  let s2 := multPow M 2 14
  let s3 := exactMult M 3 4
  let s4 := multPow M 3 9
  let s5 := exactMult M 5 4
  let s6 := multPow M 5 9
  let s7 := exactMult M 7 4
  let s8 := multPow M 7 9
  let s9 := multPow M 11 4
  let s10 := tailPowers M 13 4
  have sub : singleGate M 5 ⊆ s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10 := by
    intro x hx
    obtain ⟨⟨hx,hM⟩,hd⟩ := (mem_filter.mp hx).imp_left mem_Icc.mp
    obtain ⟨q,hq,hqx,h⟩ := gate_valuation hx (by decide : Nat.Prime 5) hd
    have he4 : 4 ≤ x.factorization q := by omega
    have hd4 : q^4 ∣ x := (hq.pow_dvd_iff_le_factorization (by omega)).mpr he4
    simp only [mem_union]
    by_cases hq2 : q=2
    · subst q
      by_cases he4 : x.factorization 2 = 4
      · have : x ∈ s0 := mem_exactMult hx hM hq he4
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl this))))))))))
      by_cases he9 : x.factorization 2 = 9
      · have : x ∈ s1 := mem_exactMult hx hM hq he9
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))))))))
      have : x ∈ s2 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this)))))))))
    by_cases hq3 : q=3
    · subst q
      by_cases he4 : x.factorization 3 = 4
      · have : x ∈ s3 := mem_exactMult hx hM hq he4
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))))))
      have : x ∈ s4 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this)))))))
    by_cases hq5 : q=5
    · subst q
      by_cases he4 : x.factorization 5 = 4
      · have : x ∈ s5 := mem_exactMult hx hM hq he4
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))))
      have : x ∈ s6 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this)))))
    by_cases hq7 : q=7
    · subst q
      by_cases he4 : x.factorization 7 = 4
      · have : x ∈ s7 := mem_exactMult hx hM hq he4
        exact (Or.inl (Or.inl (Or.inl (Or.inr this))))
      have : x ∈ s8 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inl (Or.inr this)))
    by_cases hq11 : q=11
    · subst q
      have : x ∈ s9 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inr this))
    have hq13 : 13 ≤ q := by
      by_contra! h
      interval_cases q <;> norm_num at hq <;> contradiction
    have : x ∈ s10 := mem_tailPowers hx hM hq13 hqx hd4
    exact (Or.inr this)
  have hc : ((singleGate M 5).card:ℚ) ≤ (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10).card := by exact_mod_cast card_le_card sub
  have u1 := card_union_q (s0) s1
  have u2 := card_union_q (s0 ∪ s1) s2
  have u3 := card_union_q (s0 ∪ s1 ∪ s2) s3
  have u4 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3) s4
  have u5 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4) s5
  have u6 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) s6
  have u7 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6) s7
  have u8 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7) s8
  have u9 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8) s9
  have u10 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9) s10
  have h0 := exactMult_bound (M := M) (q := 2) (e := 4) (by decide)
  change ((s0).card:ℚ) ≤ _ at h0
  norm_num at h0
  have h1 := exactMult_bound (M := M) (q := 2) (e := 9) (by decide)
  change ((s1).card:ℚ) ≤ _ at h1
  norm_num at h1
  have h2 := multi_bound M (2^14)
  change ((s2).card:ℚ) ≤ _ at h2
  norm_num at h2
  have h3 := exactMult_bound (M := M) (q := 3) (e := 4) (by decide)
  change ((s3).card:ℚ) ≤ _ at h3
  norm_num at h3
  have h4 := multi_bound M (3^9)
  change ((s4).card:ℚ) ≤ _ at h4
  norm_num at h4
  have h5 := exactMult_bound (M := M) (q := 5) (e := 4) (by decide)
  change ((s5).card:ℚ) ≤ _ at h5
  norm_num at h5
  have h6 := multi_bound M (5^9)
  change ((s6).card:ℚ) ≤ _ at h6
  norm_num at h6
  have h7 := exactMult_bound (M := M) (q := 7) (e := 4) (by decide)
  change ((s7).card:ℚ) ≤ _ at h7
  norm_num at h7
  have h8 := multi_bound M (7^9)
  change ((s8).card:ℚ) ≤ _ at h8
  norm_num at h8
  have h9 := multi_bound M (11^4)
  change ((s9).card:ℚ) ≤ _ at h9
  norm_num at h9
  have h10 := tail_bound M 13 3 (by decide) (by decide)
  change ((s10).card:ℚ) ≤ _ at h10
  norm_num at h10
  linarith [show (0:ℚ) ≤ M by positivity]

end A430

/- Scalars430 -/
namespace A430

theorem large_prime_square (k : ℕ) (hk : 26 ≤ k) : 400*k^2 ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1 = (k-1)+1 by omega, pow_succ (2:ℕ) (k-1)]
    nlinarith [Nat.mul_le_mul_right k hk]

theorem gate_size {p M : ℕ} (hM : 262144 ≤ M) (hpow : 2^(p-1) ≤ M) : 20*p ≤ M.sqrt := by
  apply Nat.le_sqrt.mpr
  by_cases hp : p ≤ 25
  · have hh : 20*p ≤ 500 := by omega
    exact (Nat.mul_self_le_mul_self hh).trans (by omega)
  · have := large_prime_square p (by omega)
    nlinarith

theorem crude_record {p M H n : ℕ} (hn : 262145 ≤ n) (hnM : n-1 ≤ M)
    (hH : H ≤ 2*n) (hp : 20*p ≤ M.sqrt) (hR : M ≤ H + 2*p*(M.sqrt+1)) :
    10*M < 23*n := by
  have hE : 512 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
  have hEE := Nat.sqrt_le M
  have hsmall : 100*M.sqrt ≤ M := by nlinarith [Nat.mul_le_mul_right M.sqrt (show 100 ≤ M.sqrt by omega)]
  have hcalc := Nat.mul_le_mul_right (M.sqrt+1) hp
  nlinarith

theorem exp_ratio (p : ℕ) (hp : 11 ≤ p) :
    69*p*(p-1) ≤ 10000*2^(p-11) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [show p+1-11=(p-11)+1 by omega, pow_succ]
    have hpc := Nat.sub_add_cancel (show 1 ≤ p by omega)
    have hh := Nat.mul_le_mul_left p (show 4 ≤ p by omega)
    have hpp : p+1-1=p := by omega
    rw [hpp]
    nlinarith [congrArg (p*·) hpc]

theorem half_exp_ratio (k : ℕ) (hk : 14 ≤ k) : 5*(2*k+1)*(2*k) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right k hk]

theorem large_p_exclusion {p M n A e : ℕ}
    (hprime : p.Prime) (hp : 11 ≤ p) (hn : 262145 ≤ n) (hM : 10*M < 23*n)
    (hE : 20*p ≤ M.sqrt) (hpow : 2^(p-1) ≤ M)
    (ha : 1000*2^(p-11)*A ≤ M)
    (he : e = ((Finset.range p).filter Nat.Prime).card)
    (hrough : n ≤ p*(p-1)*(A+2^e+2))
    (hehalf : e ≤ (p-1)/2) : False := by
  have hc := exp_ratio p hp
  have hca := Nat.mul_le_mul_right A hc
  have hAc : 3*(p*(p-1)*A) ≤ n := by nlinarith
  suffices hb : 3*(p*(p-1)*(2^e+2)) < 2*n by nlinarith
  by_cases hlarge : 29 ≤ p
  · obtain ⟨k,hk⟩ := hprime.odd_of_ne_two (by omega)
    have hkk : (p-1)/2 = k := by omega
    have hye := half_exp_ratio k (by omega)
    have hee := Nat.pow_le_pow_right (n := 2) (by decide) (show e ≤ k by omega)
    have hsq : (2^k)*(2^k) ≤ M := by rwa [←pow_add,show k+k = p-1 by omega]
    have hsm := Nat.mul_le_mul hye hee
    have hsqd := Nat.mul_self_le_mul_self hE
    have hb := Nat.sqrt_le M
    have hpk : p - 1 = 2*k := by omega
    rw [show 2*k+1=p by omega,←hpk] at hsm
    have kle : p*(p-1) ≤ p*p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  · have hp' : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
      interval_cases p <;> norm_num at *
    rcases hp' with rfl|rfl|rfl|rfl|rfl
    · have hh : ((Finset.range 11).filter Nat.Prime).card = 4 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega
    · have hh : ((Finset.range 13).filter Nat.Prime).card = 5 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega
    · have hh : ((Finset.range 17).filter Nat.Prime).card = 6 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega
    · have hh : ((Finset.range 19).filter Nat.Prime).card = 7 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega
    · have hh : ((Finset.range 23).filter Nat.Prime).card = 8 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega

end A430

/- Record430 -/
namespace A430
open Finset

theorem large_outputs {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0 = 1) (h1 : f 1 = 2) (t : ℕ) :
    ((seen f t).filter fun x => front f t 2 < x).card ≤ (peak f t).sqrt := by
  let H := front f t 2
  have hd : 2 ≤ H := Nat.le_of_dvd (front_spec f t (p := 2) (by decide)).1.1
    (front_spec f t (p := 2) (by decide)).1.2.1
  apply (le_trans · (squares_count (peak f t)))
  apply count_outputs_le hf (filter_subset ..)
  · intro hh
    have : H < f 0 := (mem_filter.mp hh).2
    omega
  · intro hh
    have : H < f 1 := (mem_filter.mp hh).2
    omega
  · intro k hk hv
    apply mem_squaresUpTo (hf.positive _) (val_le_peak (by omega : k+1 < t))
    apply square_of_odd_count (hf.positive _).ne'
    intro hc
    have hle := output_le_front hf Nat.prime_two hc
    exact (not_lt_of_ge (hle.trans (front_mono (by decide : 0<2) hk.le))) (mem_filter.mp hv).2

theorem record_control {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0 = 1) (h1 : f 1 = 2)
    {t : ℕ} (ht : 3 ≤ t) :
    ∃ p : ℕ, p.Prime ∧ 2^(p-1) ≤ peak f t ∧ peak f t < front f t p ∧
      peak f t ≤ front f t 2 + 2*p*((peak f t).sqrt+1) := by
  let M := peak f t
  let H := front f t 2
  have htM : t ≤ M := time_le_peak hf t
  obtain ⟨i,hi,hr⟩ := peak_attained (f := f) (by omega : 0 < t)
  have h2 : 2 ≤ i := by
    by_contra! hh
    interval_cases i <;> simp_all [M] <;> omega
  obtain ⟨k,hk⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
  subst i
  obtain ⟨p,hp,hd,hy,_⟩ := control_exists hf k
  obtain ⟨q,hq,hqv,hqd⟩ := gate_power (hf.positive _) hp hd
  have hpow : 2^(p-1) ≤ M := (Nat.pow_le_pow_left hq.two_le _).trans
    ((Nat.le_of_dvd (hf.positive _) hqd).trans (val_le_peak (by omega : k+1 < t)))
  have hpass : M < front f t p := by
    simpa only [hr,M] using control_passed hf hi hp hd hy
  refine ⟨p,hp,hpow,hpass,?_⟩
  by_cases hMH : M ≤ H
  · change M ≤ H + _
    omega
  let d := 2*p
  have hdp : 0 < d := Nat.mul_pos (by decide) hp.pos
  have sub : multi H d ⊆ multi M d := by
    intro x hx
    obtain ⟨h,hn,hh⟩ := mem_multi.mp hx
    exact mem_multi.mpr ⟨by omega,hn,hh⟩
  have ins : multi M d \ multi H d ⊆ (seen f t).filter fun x => H < x := by
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hv,hz,hdv⟩ := mem_multi.mp hm
    have hgt : H < x := by
      by_contra! hb
      exact hn (mem_multi.mpr ⟨hb,hz,hdv⟩)
    exact mem_filter.mpr ⟨earlier_multiple hp.pos (by omega) ((dvd_mul_left p 2).trans hdv)
      (hv.trans_lt hpass),hgt⟩
  have hc := (card_le_card ins).trans (large_outputs hf h0 h1 t)
  rw [card_sdiff_of_subset sub,multi_card,multi_card] at hc
  change M/d-H/d ≤ M.sqrt at hc
  have hb : M/d ≤ H/d + M.sqrt := by omega
  have h1' := Nat.mul_le_mul_left d hb
  rw [Nat.mul_add] at h1'
  have h2' := Nat.mul_div_le H d
  have h3' := Nat.lt_mul_div_succ M hdp
  change M ≤ H + d*(M.sqrt+1)
  rw [Nat.mul_add,Nat.mul_one] at h3' ⊢
  omega

end A430

/- Wheel430 -/
namespace A430
open Finset

def belowPrimes (p : ℕ) := (range p).filter Nat.Prime

theorem below_mem {p q : ℕ} : q ∈ belowPrimes p ↔ q < p ∧ q.Prime := by
  simp [belowPrimes]

theorem below_density (p : ℕ) (hp : 2 ≤ p) :
    1 ≤ ((p:ℚ)-1)*density (belowPrimes p) := by
  induction p, hp using Nat.le_induction with
  | base => rw [show belowPrimes 2 = ∅ by decide]; norm_num [density]
  | succ k hk ih =>
    have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    have hd := (density_bounds (P := belowPrimes k) (fun _ h => (below_mem.mp h).2)).1
    by_cases h : k.Prime
    · have he : belowPrimes (k+1) = insert k (belowPrimes k) := by
        simp [belowPrimes,range_add_one,filter_insert,h]
      have hn : k ∉ belowPrimes k := fun hh => (lt_irrefl k) (below_mem.mp hh).1
      have he2 : density (belowPrimes (k+1)) = (1-1/(k:ℚ))*density (belowPrimes k) := by
        simp [he,density,hn]
      rw [he2]
      push_cast
      have hmul : (k:ℚ)*(1-1/(k:ℚ)) = k-1 := by field_simp
      nlinarith
    · have he : belowPrimes (k+1) = belowPrimes k := by
        simp [belowPrimes,range_add_one,filter_insert,h]
      rw [he]
      push_cast
      linarith

theorem below_card (p : ℕ) (hp : p.Prime) (hbig : 3 ≤ p) :
    (belowPrimes p).card ≤ (p-1)/2 := by
  let code := fun q : ℕ => if q=2 then 0 else q/2
  have hi : Set.InjOn code (belowPrimes p : Set ℕ) := by
    intro a ha b hb h
    have ha' := (below_mem.mp ha).2
    have hb' := (below_mem.mp hb).2
    by_cases h₂ : a = 2 <;> by_cases h₃ : b = 2
    · omega
    · obtain ⟨j,hj⟩ := hb'.odd_of_ne_two h₃
      simp [code,h₂,h₃] at h
      have := hb'.two_le
      omega
    · obtain ⟨i,hi⟩ := ha'.odd_of_ne_two h₂
      simp [code,h₂,h₃] at h
      have := ha'.two_le
      omega
    · obtain ⟨i,hi⟩ := ha'.odd_of_ne_two h₂
      obtain ⟨j,hj⟩ := hb'.odd_of_ne_two h₃
      simp [code,h₂,h₃] at h
      omega
  have hs : (belowPrimes p).image code ⊆ range ((p-1)/2) := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    obtain ⟨hqp,hprime⟩ := below_mem.mp hq
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    apply mem_range.mpr
    by_cases h : q=2
    · simp [h,code];omega
    · obtain ⟨j,hj⟩ := hprime.odd_of_ne_two h
      simp [h,code];omega
  simpa only [card_image_of_injOn hi,card_range] using card_le_card hs

def wheel (p v : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (rough P ((v-1)/p)).image (p*·)

theorem wheel_card (p v : ℕ) (hp : 0 < p) (P : Finset ℕ) :
    (wheel p v P).card = (rough P ((v-1)/p)).card :=
  card_image_of_injective _ (fun i j h => Nat.eq_of_mul_eq_mul_left hp h)

theorem wheel_mem {p v x : ℕ} {P : Finset ℕ} (hp : 0 < p) (hv : 0 < v) :
    x ∈ wheel p v P ↔ ∃ k, 0 < k ∧ p*k=x ∧ x < v ∧ ∀ q ∈ P, ¬ q ∣ k := by
  simp only [wheel,mem_image,rough_mem]
  constructor
  · rintro ⟨k,⟨hk,hb,hw⟩,rfl⟩
    have hle := (Nat.le_div_iff_mul_le hp).mp hb
    rw [Nat.mul_comm] at hle
    exact ⟨k,hk,rfl,by omega,hw⟩
  · rintro ⟨k,hk,rfl,hlt,hw⟩
    refine ⟨k,⟨hk,(Nat.le_div_iff_mul_le hp).mpr ?_,hw⟩,rfl⟩
    rw [Nat.mul_comm]
    omega

theorem wheel_estimate (p v : ℕ) (P : Finset ℕ) (hp : 0 < p) (hv : 0 < v)
    (hP : ∀ q ∈ P, q.Prime) :
    |((wheel p v P).card : ℚ) - v/(p:ℚ)*density P| ≤ (2:ℚ)^P.card := by
  let k := (v-1)/p
  have e := abs_le.mp (sieve_error P hP k)
  have hD := density_bounds hP
  have hk : k*p < v := by have := Nat.div_mul_le_self (v-1) p;dsimp [k];omega
  have hvk : v ≤ (k+1)*p := by
    have := Nat.lt_mul_div_succ (v-1) hp
    rw [Nat.mul_comm p] at this
    dsimp [k]
    omega
  have hpq : (0:ℚ) < p := by exact_mod_cast hp
  have hka : (k:ℚ) ≤ v/(p:ℚ) := (le_div_iff₀ hpq).mpr (by exact_mod_cast hk.le)
  have hkb : v/(p:ℚ) ≤ (k:ℚ)+1 := (div_le_iff₀ hpq).mpr (by exact_mod_cast hvk)
  rw [wheel_card _ _ hp,abs_le]
  change -_ ≤ ((rough P k).card:ℚ) - _ ∧ _
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hka) hD.1,
    mul_nonneg (sub_nonneg.mpr hkb) hD.1]

theorem wheel_seen {f : ℕ → ℕ} {t p v : ℕ} {P : Finset ℕ} (hp : 0 < p)
    (hv : 0 < v) (hF : v ≤ front f t p) : wheel p v P ⊆ seen f t := by
  intro x hx
  obtain ⟨k,hk,rfl,hlt,_⟩ := (wheel_mem hp hv).mp hx
  exact earlier_multiple hp (Nat.mul_pos hp hk) (dvd_mul_right ..) (hlt.trans_le hF)

theorem wheel_high {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    (t : ℕ) {p v b : ℕ} (hp : p.Prime) (hb : 3 ≤ b) (hbp : b ≤ p) (hv : 0 < v)
    (hF : v ≤ front f t p) :
    (wheel p v (belowPrimes b)).card ≤ (highGates (peak f t) b).card := by
  have low (x : ℕ) (hx : x ∈ wheel p v (belowPrimes b)) : p ≤ x := by
    obtain ⟨k,hk,rfl,_⟩ := (wheel_mem hp.pos hv).mp hx
    exact Nat.le_mul_of_pos_right _ hk
  apply count_outputs_le hf (wheel_seen hp.pos hv hF)
    (fun hx => by have := low _ hx;omega) (fun hx => by have := low _ hx;omega)
  intro j hj hx
  obtain ⟨k,hk,he,_,hr⟩ := (wheel_mem hp.pos hv).mp hx
  obtain ⟨q,hq,hg,hd,_⟩ := control_exists hf j
  apply mem_highGates.mpr
  refine ⟨⟨hf.positive _,val_le_peak (by omega : j+1 < t)⟩,q,hq,?_,hg⟩
  by_contra! hsmall
  rw [←he] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have := (Nat.dvd_prime hp).mp h
    rcases this with h|h
    · exact hq.ne_one h
    · omega
  · exact hr q (below_mem.mpr ⟨hsmall,hq⟩) h

end A430

/- PrimeFront430 -/
namespace A430
open Finset

theorem large_front_lt {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n t p : ℕ} (hn : 262145 ≤ n) (hM : 10*peak f t < 23*n) (hMmin : 262144 ≤ peak f t)
    (hp : p.Prime) (hb : 11 ≤ p) (hpow : 2^(p-1) ≤ peak f t) : front f t p < n := by
  by_contra! hF
  let M := peak f t
  let P := belowPrimes p
  let A := (highGates M p).card
  let e := P.card
  have hfit := wheel_high hf h0 h1 t hp (by omega : 3 ≤ p) le_rfl (by omega : 0 < n) hF
  have hcount : ((wheel p n P).card : ℚ) ≤ A := by exact_mod_cast hfit
  have hcard := abs_le.mp (wheel_estimate p n P hp.pos (by omega)
    (fun q h => (below_mem.mp h).2))
  have hd := below_density p hp.two_le
  have hpq : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hdq : density P * ((p:ℚ)-1) ≥ 1 := by simpa [P,mul_comm] using hd
  have h1p : (1:ℚ) ≤ p := by exact_mod_cast hp.pos
  have hv : (n:ℚ)/(p:ℚ)*density P ≤ A + (2:ℚ)^e := by
    dsimp only [e]
    linarith [hcard.1]
  have hv2 : (n:ℚ)*density P ≤ (p:ℚ)*(A+(2:ℚ)^e) := by
    have := mul_le_mul_of_nonneg_right hv hpq.le
    field_simp at this
    linarith
  have vv := mul_le_mul_of_nonneg_right hv2 (sub_nonneg.mpr h1p)
  have vv' := mul_le_mul_of_nonneg_left hdq (show 0 ≤ (n:ℚ) by positivity)
  have hrough : n ≤ p*(p-1)*(A+2^e+2) := by
    have he' : (n:ℚ) ≤ (p:ℚ)*((p:ℚ)-1)*(A+(2:ℚ)^e) := by nlinarith
    have hc : (n:ℚ) ≤ (p:ℚ)*((p-1:ℕ):ℚ)*(A+(2:ℚ)^e) := by
      rw [Nat.cast_sub hp.pos,Nat.cast_one]
      exact he'
    have ha : n ≤ p*(p-1)*(A+2^e) := by exact_mod_cast hc
    exact ha.trans (Nat.mul_le_mul_left _ (by omega))
  have hgate := high11_scaled M p hb
  have hga : 1000*2^(p-11)*A ≤ M := by
    have h : (1000:ℚ) * 2^(p-11)*(A:ℚ) ≤ M := by dsimp [A];linarith [hgate]
    exact_mod_cast h
  exact large_p_exclusion hp hb hn hM (gate_size hMmin hpow) hpow hga rfl hrough
    (below_card p hp (by omega))

theorem sevenBound {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2) (t : ℕ) :
    100*front f t 7 ≤ 26*peak f t + 30000 := by
  let v := front f t 7
  have hv : 0 < v := (front_spec f t (p := 7) (by decide)).1.1
  have hv' := wheel_high hf h0 h1 t (by decide : Nat.Prime 7) (by decide : 3≤7) le_rfl hv le_rfl
  have hw : ((wheel 7 v (belowPrimes 7)).card : ℚ) ≤ (highGates (peak f t) 7).card := by
    exact_mod_cast hv'
  have hse := (abs_le.mp (wheel_estimate 7 v (belowPrimes 7) (by decide) hv
    (fun q h => (below_mem.mp h).2))).1
  have hP : belowPrimes 7 = {2,3,5} := by decide
  rw [hP] at hse hw
  norm_num [density] at hse
  have hgate := high7_bound (peak f t)
  have he : (100:ℚ)*v ≤ 26*(peak f t:ℚ)+30000 := by linarith
  exact_mod_cast he

theorem front_record_bounds {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n : ℕ} (hn : 262145 ≤ n) :
    let t := n-1
    10*peak f t < 23*n ∧
    peak f t ≤ front f t 2 + 10*((peak f t).sqrt+1) ∧ front f t 7 < n := by
  let t := n-1
  let M := peak f t
  let H := front f t 2
  have hmin : n-1 ≤ M := time_le_peak hf t
  obtain ⟨p,hp,hpow,hpass,hpeak⟩ := record_control hf h0 h1 (by dsimp [t];omega : 3 ≤ t)
  have hs := gate_size (by omega : 262144 ≤ M) hpow
  have hfront : H ≤ 2*n := by
    simpa only [t,show n-1+1=n by omega] using (front_le_mul f hf t (p := 2) (by decide))
  have hM := crude_record hn hmin hfront hs hpeak
  have hseven := sevenBound hf h0 h1 t
  have h7 : front f t 7 < n := by change 100*front f t 7 ≤ 26*M+30000 at hseven;omega
  have hsp : p ≤ 5 := by
    by_contra! h
    by_cases hh : 11 ≤ p
    · have := large_front_lt hf h0 h1 hn hM (by omega) hp hh hpow
      change M < front f t p at hpass
      omega
    · have : p=7 := by interval_cases p <;> norm_num at *
      subst p
      change M < front f t 7 at hpass
      omega
  exact ⟨hM,hpeak.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show 2*p ≤ 10 by omega)) _),h7⟩

end A430

/- Center430 -/
namespace A430
open Finset
open scoped BigOperators

def residueBlock (L U d r : ℕ) : Finset ℕ :=
  (Ico L U).filter (fun x => Nat.ModEq d x r)

theorem residueBlock_bounds (L U d r : ℕ) (hd : 0 < d) (hLU : L ≤ U) :
    ((U : ℚ) - L) / d - 1 ≤ (residueBlock L U d r).card ∧
    ((residueBlock L U d r).card : ℚ) ≤ ((U : ℚ) - L) / d + 1 := by
  have hc := Nat.Ico_filter_modEq_card L U hd r
  change (((residueBlock L U d r).card : ℕ) : ℤ) = _ at hc
  have hm : ((L : ℚ) - r) / d ≤ ((U : ℚ) - r) / d := by gcongr
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hm))] at hc
  have hq : ((residueBlock L U d r).card : ℚ) =
      (⌈((U : ℚ) - r) / d⌉ : ℤ) - (⌈((L : ℚ) - r) / d⌉ : ℤ) := by exact_mod_cast hc
  have hdiff : ((U : ℚ)-r)/d - ((L : ℚ)-r)/d = ((U : ℚ)-L)/d := by ring
  obtain h1 := Int.le_ceil (((L : ℚ) - r) / d)
  obtain h2 := Int.le_ceil (((U : ℚ) - r) / d)
  obtain h3 := Int.ceil_lt_add_one (((L : ℚ) - r) / d)
  obtain h4 := Int.ceil_lt_add_one (((U : ℚ) - r) / d)
  constructor <;> linarith

def fourthExceptions (L U : ℕ) : Finset ℕ :=
  (Icc 7 U.sqrt.sqrt).biUnion fun q => residueBlock L U (q^4) 0

private theorem quartic_tail_aux (T : ℕ) :
    (∑ i ∈ range T, 1 / ((i : ℚ) + 7)^4) ≤
      (1 / 6 - 1 / ((T : ℚ) + 6))/49 := by
  induction T with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have h : 1 / ((n : ℚ) + 7)^4 ≤
      (1 / ((n : ℚ) + 6) - 1 / ((n : ℚ) + 7))/49 := by
      have h6 : 0 < (n : ℚ) + 6 := by positivity
      have h7 : 0 < (n : ℚ) + 7 := by positivity
      field_simp
      nlinarith [sq_nonneg (n : ℚ), show 0 ≤ (n : ℚ)^3 by positivity]
    have he : (n : ℚ) + 1 + 6 = n + 7 := by ring
    rw [he]
    linarith

theorem quartic_tail (T : ℕ) :
    (∑ q ∈ Icc 7 T, 1 / (q : ℚ)^4) ≤ 1/294 := by
  rw [← Ico_add_one_right_eq_Icc]
  by_cases h : 7 ≤ T+1
  · rw [sum_Ico_eq_sum_range]
    have H := quartic_tail_aux (T+1-7)
    simp only [Nat.cast_add, Nat.cast_ofNat] at *
    have hn : 0 ≤ 1/(((T+1-7 : ℕ) : ℚ)+6) := by positivity
    simpa only [add_comm (7 : ℚ), add_comm (7 : ℕ)] using H.trans (by linarith)
  · rw [Ico_eq_empty (by omega : ¬7 < T+1)]
    norm_num
    
theorem fourthExceptions_bound (L U : ℕ) (hLU : L ≤ U) :
    ((fourthExceptions L U).card : ℚ) ≤ ((U : ℚ) - L)/294 + U.sqrt.sqrt := by
  have h := @card_biUnion_le _ _ _ (Icc 7 U.sqrt.sqrt) (fun q => residueBlock L U (q^4) 0)
  have h' : ((fourthExceptions L U).card : ℚ) ≤
      ∑ q ∈ Icc 7 U.sqrt.sqrt, ((residueBlock L U (q^4) 0).card : ℚ) := by
    exact_mod_cast h
  have hu : 0 ≤ (U : ℚ) - L := by exact sub_nonneg.mpr (by exact_mod_cast hLU)
  calc
    _ ≤ _ := h'
    _ ≤ ∑ q ∈ Icc 7 U.sqrt.sqrt, (((U : ℚ)-L) * (1/(q : ℚ)^4) + 1) := by
      gcongr with q hq
      have qpos : 0 < q := by have := (mem_Icc.mp hq).1; omega
      calc
        _ ≤ ((U : ℚ)-L) / ((q^4 : ℕ) : ℚ) + 1 :=
          (residueBlock_bounds L U (q^4) 0 (by positivity) hLU).2
        _ = _ := by push_cast; ring
    _ = ((U : ℚ)-L) * (∑ q ∈ Icc 7 U.sqrt.sqrt, 1/(q : ℚ)^4) + (Icc 7 U.sqrt.sqrt).card := by
      simp [sum_add_distrib, mul_sum]
    _ ≤ _ := by
      have hcard : (Icc 7 U.sqrt.sqrt).card ≤ U.sqrt.sqrt := by simp
      have hcard' : ((Icc 7 U.sqrt.sqrt).card : ℚ) ≤ U.sqrt.sqrt := by exact_mod_cast hcard
      have ht := mul_le_mul_of_nonneg_left (quartic_tail U.sqrt.sqrt) hu
      linarith

end A430



namespace A430
open Finset
open scoped BigOperators

def safe3 (x : ℕ) : Prop :=
  2 ∣ x ∧ 3 ∣ x.divisors.card ∧ ∀ p : ℕ, p.Prime → p ∣ x.divisors.card → p = 2 ∨ p = 3

noncomputable instance safe3Decidable (x : ℕ) : Decidable (safe3 x) := Classical.propDecidable _

abbrev ValTriple := ℕ × ℕ × ℕ

def cleanTriples : Finset ValTriple :=
  (({1,2,3,5} : Finset ℕ).product
    (({0,1,2,3} : Finset ℕ).product {0,1,2,3})).filter
      (fun t => t.1 = 2 ∨ t.1 = 5 ∨ t.2.1 = 2 ∨ t.2.2 = 2)

def scaleOf (t : ValTriple) : ℕ := 2^t.1 * 3^t.2.1 * 5^t.2.2

def units30 : Finset ℕ := {1,7,11,13,17,19,23,29}

def scaledClass (L U : ℕ) (t : ValTriple) : Finset ℕ :=
  units30.biUnion fun r => residueBlock L U (scaleOf t * 30) (scaleOf t * r)

def cleanUnion (L U : ℕ) : Finset ℕ := cleanTriples.biUnion (scaledClass L U)

theorem units30_props : ∀ r ∈ units30, r < 30 ∧ r.Coprime 30 := by decide

theorem scales_positive (t : ValTriple) : 0 < scaleOf t := by unfold scaleOf; positivity

theorem scaledClass_quotient {L U x : ℕ} {t : ValTriple} (hx : x ∈ scaledClass L U t) :
    ∃ z, x = scaleOf t * z ∧ z.Coprime 30 := by
  obtain ⟨r, hr, h⟩ := mem_biUnion.mp hx
  obtain ⟨_, hm⟩ := mem_filter.mp h
  have hd := (hm.dvd_iff (dvd_mul_right (scaleOf t) 30)).mpr (dvd_mul_right _ _)
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, hz, ?_⟩
  rw [hz] at hm
  have hzmod := Nat.ModEq.mul_left_cancel' (scales_positive t).ne' hm
  exact hzmod.gcd_eq.trans (units30_props _ hr).2

theorem triple_values {t : ValTriple} {x : ℕ} (hc : ∃ z, x = scaleOf t * z ∧ z.Coprime 30) :
    (x.factorization 2, x.factorization 3, x.factorization 5) = t ∧ x ≠ 0 := by
  obtain ⟨z, rfl, hz⟩ := hc
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have h0 (p : ℕ) (hp : 1 < p) (hd : p ∣ 30) : z.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => Nat.not_coprime_of_dvd_of_dvd hp h hd hz)
  have h2 := h0 2 (by decide) (by decide)
  have h3 := h0 3 (by decide) (by decide)
  have h5 := h0 5 (by decide) (by decide)
  have h3p : Nat.Prime 3 := by decide
  have h5p : Nat.Prime 5 := by decide
  constructor
  · rcases t with ⟨e,f,g⟩
    simp only [scaleOf, Nat.factorization_mul (by positivity : 2^e * 3^f * 5^g ≠ 0) hz0,
      Nat.factorization_mul (by positivity : 2^e * 3^f ≠ 0) (by positivity : 5^g ≠ 0),
      Nat.factorization_mul (by positivity : 2^e ≠ 0) (by positivity : 3^f ≠ 0),
      Nat.prime_two.factorization_pow, h3p.factorization_pow, h5p.factorization_pow,
      Finsupp.add_apply, h2,h3,h5]
    simp
  · exact mul_ne_zero (scales_positive _).ne' hz0

theorem scaledClass_card_lower (L U : ℕ) (hLU : L ≤ U) (t : ValTriple) :
    ((U : ℚ) - L) * (8 / ((scaleOf t : ℚ) * 30)) - 8 ≤ (scaledClass L U t).card := by
  have hc : (scaledClass L U t).card =
      ∑ r ∈ units30, (residueBlock L U (scaleOf t * 30) (scaleOf t * r)).card := by
    refine card_biUnion ?_
    intro r hr s hs hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    have h' := Nat.ModEq.mul_left_cancel' (scales_positive t).ne' h
    have hr' := (units30_props r hr).1
    have hs' := (units30_props s hs).1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hs'] using h'
  rw [hc, Nat.cast_sum]
  have hs : ∑ r ∈ units30, (((U:ℚ)-L) / (scaleOf t * 30 : ℕ) - 1) ≤
      ∑ r ∈ units30, ((residueBlock L U (scaleOf t * 30) (scaleOf t * r)).card : ℚ) :=
    sum_le_sum fun r _ => (residueBlock_bounds L U _ _ (by have := scales_positive t; positivity) hLU).1
  have hc8 : units30.card = 8 := by decide
  simp [hc8] at hs
  have he : ((U:ℚ)-L) * (8 / ((scaleOf t : ℚ)*30)) =
      8 * (((U:ℚ)-L) / ((scaleOf t : ℚ)*30)) := by ring
  rw [he]
  linarith only [hs]

theorem cleanUnion_card_lower (L U : ℕ) (hLU : L ≤ U) :
    ((U : ℚ) - L) * (3461/20250) - 368 ≤ (cleanUnion L U).card := by
  have hc : (cleanUnion L U).card = ∑ t ∈ cleanTriples, (scaledClass L U t).card := by
    refine card_biUnion ?_
    intro t ht s hs hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact (triple_values (scaledClass_quotient hx)).1.symm.trans
      (triple_values (scaledClass_quotient hy)).1
  rw [hc, Nat.cast_sum]
  have hsum := sum_le_sum (s := cleanTriples) (fun t _ => scaledClass_card_lower L U hLU t)
  have hden : (∑ t ∈ cleanTriples, (8 : ℚ) / ((scaleOf t : ℚ) * 30)) = 3461/20250 := by decide +kernel
  have hcard : cleanTriples.card = 46 := by decide +kernel
  simpa [sum_sub_distrib, ← mul_sum, hden, hcard, show (46 : ℚ)*8=368 by norm_num] using hsum

end A430



namespace A430
open Finset

private theorem clean_triples_facts : ∀ t ∈ cleanTriples,
    (t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 5) ∧
    t.2.1 ≤ 3 ∧ t.2.2 ≤ 3 ∧ (t.1 = 2 ∨ t.1 = 5 ∨ t.2.1 = 2 ∨ t.2.2 = 2) := by decide +kernel

private theorem prime_of_small_exponent {p e : ℕ} (hp : Nat.Prime p)
    (he : e ≤ 3 ∨ e = 5) (hd : p ∣ e + 1) : p = 2 ∨ p = 3 := by
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  have h5 : e ≤ 5 := by omega
  have h6 : p ≤ 6 := by omega
  interval_cases p <;> norm_num at *
  interval_cases e <;> norm_num at *

private theorem prime_below_seven {q : ℕ} (hq : q.Prime) (h : q < 7) :
    q = 2 ∨ q = 3 ∨ q = 5 := by interval_cases q <;> norm_num at *

set_option maxRecDepth 4096 in
theorem cleanUnion_sdiff_subset (L U : ℕ) :
    cleanUnion L U \ fourthExceptions L U ⊆ (Ico L U).filter safe3 := by
  intro x hx
  obtain ⟨hc, hb⟩ := (Finset.mem_sdiff (a := x) (s := cleanUnion L U) (t := fourthExceptions L U)).mp hx
  obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hc
  obtain ⟨r, hr, hxres⟩ := mem_biUnion.mp hxt
  have hI : x ∈ Ico L U := (mem_filter.mp hxres).1
  obtain ⟨hvals,hxpos⟩ := triple_values (scaledClass_quotient hxt)
  rcases t with ⟨e,f,g⟩
  simp only [Prod.mk.injEq] at hvals
  obtain ⟨h2,h3,h5⟩ := hvals
  obtain ⟨he,hf,hg,hgate⟩ := clean_triples_facts (e,f,g) ht
  change e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 5 at he
  change f ≤ 3 at hf
  change g ≤ 3 at hg
  change e = 2 ∨ e = 5 ∨ f = 2 ∨ g = 2 at hgate
  have htriple (q : ℕ) (hq : Nat.Prime q) (hval : x.factorization q = 2 ∨ x.factorization q = 5) :
      3 ∣ x.divisors.card := by
    have hqd := (hq.dvd_iff_one_le_factorization hxpos).mpr (by omega : 1 ≤ x.factorization q)
    rw [Nat.card_divisors hxpos]
    have hqmem := (Nat.mem_primeFactors_of_ne_zero hxpos).mpr ⟨hq,hqd⟩
    refine dvd_trans ?_ (dvd_prod_of_mem (fun u => x.factorization u + 1) hqmem)
    rcases hval with h|h <;> rw [h] <;> decide
  refine mem_filter.mpr ⟨hI, (Nat.prime_two.dvd_iff_one_le_factorization hxpos).mpr (by omega), ?_, ?_⟩
  · rcases hgate with h|h|h|h
    · exact htriple 2 (by decide) (Or.inl (h2.trans h))
    · exact htriple 2 (by decide) (Or.inr (h2.trans h))
    · exact htriple 3 (by decide) (Or.inl (h3.trans h))
    · exact htriple 5 (by decide) (Or.inl (h5.trans h))
  · intro p hp hpdiv
    rw [Nat.card_divisors hxpos, hp.prime.dvd_finsetProd_iff] at hpdiv
    obtain ⟨q, hqmem, hqdiv⟩ := hpdiv
    have hq := Nat.prime_of_mem_primeFactors hqmem
    refine prime_of_small_exponent hp ?_ hqdiv
    by_cases hq7 : q < 7
    · have hql := prime_below_seven hq hq7
      rcases hql with rfl|rfl|rfl <;> omega
    · left
      by_contra! hv
      have hxd := (hq.pow_dvd_iff_le_factorization hxpos).mpr hv
      have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hxpos) hxd).trans (mem_Ico.mp hI).2.le
      have hqs : q ≤ U.sqrt.sqrt := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by nlinarith only [hle]))
      exact hb (mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨by omega,hqs⟩,
        mem_filter.mpr ⟨hI,Nat.modEq_zero_iff_dvd.mpr hxd⟩⟩)

theorem safe3_count (L U : ℕ) (hLU : L ≤ U) :
    U-L ≤ 6*(((Ico L U).filter safe3).card + 368 + U.sqrt.sqrt) := by
  have hsimple := card_le_card (cleanUnion_sdiff_subset L U)
  have hu : (cleanUnion L U).card ≤ ((Ico L U).filter safe3).card + (fourthExceptions L U).card := by
    exact (card_le_card_sdiff_add_card (s := cleanUnion L U) (t := fourthExceptions L U)).trans
      (Nat.add_le_add_right hsimple _)
  have hu' : ((cleanUnion L U).card : ℚ) ≤ ((Ico L U).filter safe3).card + ((fourthExceptions L U).card : ℚ) := by exact_mod_cast hu
  have hlen : (L : ℚ) ≤ U := by exact_mod_cast hLU
  have hq := fourthExceptions_bound L U hLU
  have hlow := cleanUnion_card_lower L U hLU
  have hint : (U : ℚ)-L ≤ 6*((((Ico L U).filter safe3).card : ℚ) + 368 + U.sqrt.sqrt) := by linarith
  rw [← Nat.cast_sub hLU] at hint
  exact_mod_cast hint

end A430



namespace A430
open Finset

private theorem odd3_block_upper (L R : ℕ) (hle : L ≤ R) :
    6*(residueBlock L R 6 3).card ≤ R-L+6 := by
  have h := (residueBlock_bounds L R 6 3 (by decide) hle).2
  have h' : 6*((residueBlock L R 6 3).card : ℚ) ≤ (R:ℚ)-L+6 := by norm_num at h; linarith
  rw [← Nat.cast_sub hle] at h'
  exact_mod_cast h'

private theorem sqrt_budget {H M : ℕ} (hle : H ≤ M + 2) (hM : 262144 ≤ M) :
    370 + H.sqrt.sqrt ≤ M.sqrt := by
  have he : 512 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
  have hm := Nat.lt_succ_sqrt M
  have hh : H.sqrt < M.sqrt+2 := Nat.sqrt_lt.mpr (by nlinarith)
  have hq := Nat.sqrt_le H.sqrt
  by_contra! h
  have hbig : 142 ≤ H.sqrt.sqrt := by omega
  nlinarith [Nat.mul_le_mul_left H.sqrt.sqrt hbig]

private theorem clean_next {f : ℕ → ℕ} (hf : GoodSeq f) (k : ℕ) (hs : safe3 (f (k+1)))
    (hcross : front f (k+2) 3 < front f (k+2) 2) :
    f (k+2) = front f (k+2) 3 ∧ f (k+2) % 6 = 3 := by
  obtain ⟨p,hp,hd,hy,hfnt⟩ := control_exists hf k
  have hpc := hs.2.2 p hp hd
  have h3p : Nat.Prime 3 := by decide
  have hft : f (k+2) = front f (k+2) 3 := by
    rcases hpc with rfl|rfl
    · have := output_le_front hf h3p hs.2.1
      omega
    · exact hfnt
  refine ⟨hft,?_⟩
  obtain ⟨hz,h3,hnew⟩ := (front_spec f (k+2) (p:=3) (by decide)).1
  have hodd : ¬2 ∣ front f (k+2) 3 := fun h =>
    (not_le_of_gt hcross) ((front_spec f (k+2) (p:=2) (by decide)).2 ⟨hz,h,hnew⟩)
  rw [hft]
  omega

theorem front_three_catchup {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    (t : ℕ) (hM : 262144 ≤ peak f t) :
    front f t 2 ≤ front f t 3 + 12*(peak f t).sqrt := by
  classical
  let H := front f t 2
  let R := front f t 3
  let E := (peak f t).sqrt
  change H ≤ R + 12*E
  by_cases hHR : H ≤ R
  · omega
  let S := (range (t+1)).filter (fun s => front f s 2 ≤ front f s 3)
  have sn : S.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    have h2 : front f 0 2 ≤ 2 := (front_spec f 0 (p:=2) (by decide)).2
      ⟨by decide,dvd_rfl,by simp [seen]⟩
    have h3s := (front_spec f 0 (p:=3) (by decide)).1
    have := Nat.le_of_dvd h3s.1 h3s.2.1
    omega
  let s := S.max' sn
  obtain ⟨hsi,hsc⟩ := mem_filter.mp (S.max'_mem sn)
  have hst : s ≤ t := by have := mem_range.mp hsi; omega
  change front f s 2 ≤ front f s 3 at hsc
  let L := front f s 2
  have hLR : L ≤ R := hsc.trans (front_mono (by decide) hst)
  have hLH : L ≤ H := front_mono (by decide) hst
  have hlpos : 0 < L := (front_spec f s (p:=2) (by decide)).1.1
  have hlast {j : ℕ} (h1j : s < j) (h2j : j ≤ t) : front f j 3 < front f j 2 := by
    by_contra! h
    have hm : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
    have hle : j ≤ s := S.le_max' j hm
    omega
  let G := (Ico L H).filter safe3
  let A := (seen f s).filter fun x => L < x
  let V := residueBlock L R 6 3
  let J := (range t).filter fun i => f (i+1) ∈ V
  have hcover : G ⊆ (A ∪ {f (t-1)}) ∪ J.image f := by
    intro x hx
    obtain ⟨hmem,hclean⟩ := mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hmem
    obtain ⟨i,hi,rfl⟩ := mem_seen_iff.mp (earlier_multiple (by decide) (hlpos.trans_le hlo) hclean.1 hhi)
    by_cases hb : i < s
    · have his : f i ∈ seen f s := mem_seen_iff.mpr ⟨i,hb,rfl⟩
      have hne : L ≠ f i := by
        intro h
        apply (front_spec f s (p:=2) (by decide)).1.2.2
        change L ∈ seen f s
        simpa only [h] using his
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨his,lt_of_le_of_ne hlo hne⟩))
    by_cases hend : i+1 = t
    · have he : i=t-1 := by omega
      exact mem_union_left _ (mem_union_right _ (by simp [he]))
    have hit : i+1 < t := by omega
    have hip : 0 < i := by
      by_contra! h
      have hI : i=0 := by omega
      have hd := hclean.1
      simp [hI,h0] at hd
    let k := i-1
    have hk : k+1=i := by dsimp [k]; omega
    have hk2 : k+2=i+1 := by omega
    have hft := clean_next hf k (hk.symm ▸ hclean) (hk2.symm ▸ hlast (by omega) hit.le)
    rw [hk2] at hft
    have h3s := (front_spec f (i+1) (p:=3) (by decide)).1
    have hpast := front_mono (f:=f) (p:=3) (by decide) (show s ≤ i + 1 by omega)
    have hu := front_mono (f:=f) (p:=3) (by decide) hit.le
    have hne : f (i+1) ≠ R := by
      intro h
      exact (front_spec f t (p:=3) (by decide)).1.2.2 (mem_seen_iff.mpr ⟨i+1,hit,h⟩)
    have hV : f (i+1) ∈ V := mem_filter.mpr ⟨mem_Ico.mpr ⟨hsc.trans (hft.1.symm ▸ hpast),
      lt_of_le_of_ne (hft.1.symm ▸ hu) hne⟩,hft.2⟩
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hV⟩,rfl⟩)
  have hA : A.card ≤ E := (large_outputs hf h0 h1 s).trans (Nat.sqrt_le_sqrt (peak_mono hst))
  have hinj : Function.Injective (fun i => f (i+1)) := fun i j h => by have := hf.injective h; omega
  have hJV : J.image (fun i => f (i+1)) ⊆ V := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  have hJ := card_le_card hJV
  rw [card_image_of_injective _ hinj] at hJ
  have hg : G.card ≤ A.card+1+V.card := by
    have hc := (card_le_card hcover).trans (card_union_le _ _)
    have hca := card_union_le A {f (t-1)}
    have hci := (card_image_le (s:=J) (f:=f))
    simp only [card_singleton] at hca
    omega
  have hsieve : H-L ≤ 6*(G.card+368+H.sqrt.sqrt) := safe3_count L H hLH
  have hodd : 6*V.card ≤ R-L+6 := odd3_block_upper L R hLR
  have hbudget : 370 + H.sqrt.sqrt ≤ E := sqrt_budget (front_le_peak_add f t (by decide)) hM
  omega

end A430

/- LowCounts430 -/
namespace A430
open Finset

theorem wheel_dvd {p v x : ℕ} {P : Finset ℕ} (hp : 0 < p) (hv : 0 < v)
    (h : x ∈ wheel p v P) : p ∣ x := by
  obtain ⟨k,_,rfl,_⟩ := (wheel_mem hp hv).mp h
  exact dvd_mul_right ..

theorem wheel_avoids {p v x q : ℕ} {P : Finset ℕ} (hp : 0 < p) (hv : 0 < v)
    (hq : q.Prime) (hqP : q ∈ P) (hd : ¬ q ∣ p) (h : x ∈ wheel p v P) : ¬ q ∣ x := by
  obtain ⟨k,_,rfl,_,hk⟩ := (wheel_mem hp hv).mp h
  exact fun d => hk q hqP ((hq.dvd_mul.mp d).resolve_left hd)

theorem mem_wheel_of {x p v : ℕ} {P : Finset ℕ} (hp : 0 < p) (hx : 0 < x) (hv : x < v)
    (hd : p ∣ x) (h : ∀ q ∈ P, ¬q ∣ x) : x ∈ wheel p v P := by
  obtain ⟨k,rfl⟩ := hd
  exact (wheel_mem hp (hx.trans hv)).mpr ⟨k,Nat.pos_of_mul_pos_left hx,rfl,hv,
    fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _)⟩

theorem small_wheels (v : ℕ) (hv : 0 < v) :
    |((wheel 2 v (belowPrimes 2)).card : ℚ) - v/2| ≤ 1 ∧
    |((wheel 3 v (belowPrimes 3)).card : ℚ) - v/6| ≤ 2 ∧
    |((wheel 5 v (belowPrimes 5)).card : ℚ) - v/15| ≤ 4 ∧
    |((wheel 35 v (belowPrimes 5)).card : ℚ) - v/105| ≤ 4 := by
  have E (p b : ℕ) (hp : 0 < p) := wheel_estimate p v (belowPrimes b) hp hv
    (fun q h => (below_mem.mp h).2)
  have d2 : density (belowPrimes 2) = 1 := by
    rw [show belowPrimes 2 = ∅ by decide]; simp [density]
  have d3 : density (belowPrimes 3) = 1/2 := by
    rw [show belowPrimes 3 = {2} by decide]; norm_num [density]
  have d5 : density (belowPrimes 5) = 1/3 := by
    rw [show belowPrimes 5 = {2,3} by decide]; norm_num [density]
  have h2 := E 2 2 (by decide)
  have h3 := E 3 3 (by decide)
  have h5 := E 5 5 (by decide)
  have h35 := E 35 5 (by decide)
  rw [d2,show (belowPrimes 2).card=0 by decide] at h2
  rw [d3,show (belowPrimes 3).card=1 by decide] at h3
  rw [d5,show (belowPrimes 5).card=2 by decide] at h5 h35
  norm_num at h2 h3 h5 h35
  convert And.intro h2 (And.intro h3 (And.intro h5 h35)) using 1
  ring_nf

theorem total_upper {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2) (t : ℕ) :
    let H := front f t 2
    let M := peak f t
    (t:ℚ) ≤ 2*(H:ℚ)/3 + M.sqrt + 5*(M:ℚ)/48 + 5 := by
  let H := front f t 2
  let M := peak f t
  let S := seen f t
  let T := S.filter (fun x => ¬2 ∣ x ∧ ¬3 ∣ x ∧ x ≠ 1)
  let E := S.filter (fun x => H < x)
  let W2 := wheel 2 (H+1) (belowPrimes 2)
  let W3 := wheel 3 (H+1) (belowPrimes 3)
  have hT : T.card ≤ (highGates M 5).card := by
    apply count_outputs_le hf (filter_subset ..)
      (fun h => (mem_filter.mp h).2.2.2 h0)
      (fun h => (mem_filter.mp h).2.1 (by simp [h1]))
    intro k hk hv
    obtain ⟨p,hp,hd,hy,_⟩ := control_exists hf k
    have info := (mem_filter.mp hv).2
    have hpb : 5 ≤ p := by
      by_contra! hh
      interval_cases p <;> norm_num at hp
      · exact info.1 hy
      · exact info.2.1 hy
    exact mem_highGates.mpr ⟨⟨hf.positive _,val_le_peak (by omega : k+1 < t)⟩,p,hp,hpb,hd⟩
  have hs : S ⊆ W2 ∪ W3 ∪ E ∪ T ∪ {1} := by
    intro x hx
    have hxpos : 0 < x := by obtain ⟨i,_,rfl⟩ := mem_seen_iff.mp hx;exact hf.positive _
    by_cases h : x=1
    · exact mem_union_right _ (by simp [h])
    apply mem_union_left
    by_cases he : H < x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,he⟩))
    have hh : x < H+1 := by omega
    by_cases h2 : 2∣x
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      exact mem_wheel_of (by decide) hxpos hh h2 (by rw [show belowPrimes 2=∅ by decide]; simp)
    by_cases h3 : 3∣x
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_right
      exact mem_wheel_of (by decide) hxpos hh h3 (by simpa [show belowPrimes 3={2} by decide] using h2)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,h2,h3,h⟩)
  have hb : t ≤ W2.card + W3.card + E.card + T.card + 1 := by
    calc
      t = S.card := (seen_card hf t).symm
      _ ≤ _ := card_le_card hs
      _ ≤ _ := by
        have h1 := card_union_le (W2 ∪ W3 ∪ E ∪ T) ({1}:Finset ℕ)
        have h2 := card_union_le (W2 ∪ W3 ∪ E) T
        have h3 := card_union_le (W2 ∪ W3) E
        have h4 := card_union_le W2 W3
        simp only [card_singleton] at h1
        omega
  have hbr : (t:ℚ) ≤ W2.card + (W3.card:ℚ) + E.card + T.card + 1 := by exact_mod_cast hb
  have hws := small_wheels (H+1) (by omega)
  have hw2 := (abs_le.mp hws.1).2
  have hw3 := (abs_le.mp hws.2.1).2
  have hE : (E.card:ℚ) ≤ M.sqrt := by exact_mod_cast large_outputs hf h0 h1 t
  have hTr : (T.card:ℚ) ≤ (highGates M 5).card := by exact_mod_cast hT
  have hgate := high5_bound M
  change (t:ℚ) ≤ 2*(H:ℚ)/3 + M.sqrt + 5*(M:ℚ)/48 + 5
  dsimp only [W2,W3] at hbr
  push_cast at hw2 hw3
  linarith

theorem disjoint_lower {f : ℕ → ℕ} (hf : GoodSeq f) {t n : ℕ}
    (hn : 0 < n) (hF : n ≤ front f t 5) :
    let H := front f t 2
    let R := front f t 3
    (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15 ≤ t + 7 := by
  let H := front f t 2
  let R := front f t 3
  have hH : 0 < H := (front_spec f t (p := 2) (by decide)).1.1
  have hR : 0 < R := (front_spec f t (p := 3) (by decide)).1.1
  let W2 := wheel 2 H (belowPrimes 2)
  let W3 := wheel 3 R (belowPrimes 3)
  let W5 := wheel 5 n (belowPrimes 5)
  have d23 : Disjoint W2 W3 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hR Nat.prime_two (by decide) (by decide) hb (wheel_dvd (by decide) hH ha))
  have d25 : Disjoint W2 W5 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hn Nat.prime_two (by decide) (by decide) hb (wheel_dvd (by decide) hH ha))
  have d35 : Disjoint W3 W5 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hn Nat.prime_three (by decide) (by decide) hb (wheel_dvd (by decide) hR ha))
  have hsub : W2 ∪ W3 ∪ W5 ⊆ seen f t := union_subset
    (union_subset (wheel_seen (by decide) hH le_rfl) (wheel_seen (by decide) hR le_rfl))
    (wheel_seen (by decide) hn hF)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d25,d35⟩),card_union_of_disjoint d23,
    seen_card hf] at hc
  have hc' : (W2.card:ℚ) + W3.card + W5.card ≤ t := by exact_mod_cast hc
  dsimp only [W2,W3,W5] at hc'
  have h2 := (abs_le.mp (small_wheels H hH).1).1
  have h3 := (abs_le.mp (small_wheels R hR).2.1).1
  have h5 := (abs_le.mp (small_wheels n hn).2.2.1).1
  change (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15 ≤ t + 7
  linarith

theorem five_gate_budget {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {t n : ℕ} (hn : 0 < n) (hF : n ≤ front f t 5) :
    let M := peak f t
    let F7 := front f t 7
    (n:ℚ)/15 - 4 ≤ 17*(M:ℚ)/400+5 + (F7:ℚ)/105+4 + (M:ℚ)/1000 := by
  let M := peak f t
  let F7 := front f t 7
  let W := wheel 5 n (belowPrimes 5)
  let V := wheel 35 F7 (belowPrimes 5)
  have hF7 : 0 < F7 := (front_spec f t (p := 7) (by decide)).1.1
  have dv (x : ℕ) (h : x ∈ W) : 5 ∣ x := wheel_dvd (by decide) hn h
  have avoid (x : ℕ) (hx : x ∈ W) (q : ℕ) (hq : q ∈ belowPrimes 5) : ¬q ∣ x := by
    obtain ⟨hl,hp⟩ := below_mem.mp hq
    have hq5 : ¬q ∣ 5 := by
      intro hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with he|he
      · exact hp.ne_one he
      · omega
    exact wheel_avoids (by decide) hn hp hq hq5 hx
  have hdelta : (W \ V).card ≤ (singleGate M 5 ∪ highGates M 11).card := by
    apply count_outputs_le hf (sdiff_subset.trans (wheel_seen (by decide) hn hF))
    · intro hx
      have h := dv _ (mem_sdiff.mp hx).1
      rw [h0] at h
      exact (by decide : ¬5 ∣ 1) h
    · intro hx
      have h := dv _ (mem_sdiff.mp hx).1
      rw [h1] at h
      exact (by decide : ¬5 ∣ 2) h
    · intro k hk hx
      obtain ⟨hw,hnv⟩ := mem_sdiff.mp hx
      obtain ⟨p,hp,hd,hy,_⟩ := control_exists hf k
      have hv : f (k+1) ∈ Icc 1 M := mem_Icc.mpr ⟨hf.positive _,val_le_peak (by omega : k+1 < t)⟩
      by_cases hp5 : p = 5
      · subst p
        exact mem_union_left _ (mem_filter.mpr ⟨hv,hd⟩)
      by_cases hp11 : 11 ≤ p
      · exact mem_union_right _ (mem_highGates.mpr ⟨mem_Icc.mp hv,p,hp,hp11,hd⟩)
      have hpl : 5 ≤ p := by
        by_contra! hlt
        exact avoid _ hw p (below_mem.mpr ⟨hlt,hp⟩) hy
      have hpu : p ≤ 10 := by omega
      have hp7 : p = 7 := by
        interval_cases p <;> norm_num at hp <;> first | rfl | contradiction
      subst p
      exfalso
      apply hnv
      have h35 : 35 ∣ f (k+2) :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) (dv _ hw) hy
      exact mem_wheel_of (by decide) (hf.positive _) (control_passed hf hk hp hd hy) h35 (avoid _ hw)
  have hc : W.card ≤ (singleGate M 5).card + (highGates M 11).card + V.card := by
    have hsplit : W.card ≤ (W \ V).card + V.card := card_le_card_sdiff_add_card
    have hu := card_union_le (singleGate M 5) (highGates M 11)
    omega
  have hq : (W.card:ℚ) ≤ (singleGate M 5).card + ((highGates M 11).card:ℚ) + V.card := by
    exact_mod_cast hc
  have hw := (abs_le.mp (small_wheels n hn).2.2.1).1
  have h35 := (abs_le.mp (small_wheels F7 hF7).2.2.2).2
  have h5 := single5_bound M
  have h11 := high11_bound M
  dsimp only [W,V] at hq
  change (n:ℚ)/15 - 4 ≤ 17*(M:ℚ)/400+5 + (F7:ℚ)/105+4 + (M:ℚ)/1000
  linarith

end A430

/- Limit430 -/
namespace A430
open OMA.S_oeis_a356430

theorem sqrt_small {n M : ℕ} (hn : 262145 ≤ n) (hM : 10*M < 23*n) :
    336*M.sqrt < n := by
  by_contra! h
  have hh := Nat.mul_self_le_mul_self h
  have hh' := Nat.sqrt_le M
  have hh'' := Nat.mul_le_mul_left n hn
  nlinarith

theorem separated_fronts {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n : ℕ} (hn : 262145 ≤ n) :
    let t := n-1
    n < front f t 2 ∧ n < front f t 3 ∧ front f t 5 < n := by
  let t := n-1
  let H := front f t 2
  let R := front f t 3
  let M := peak f t
  let E := M.sqrt
  let F := front f t 7
  have ht : t+1=n := by dsimp [t];omega
  have hmin : 262144 ≤ M := le_trans (by omega : 262144 ≤ t) (time_le_peak hf t)
  obtain ⟨hrough,hmax,_⟩ := front_record_bounds hf h0 h1 hn
  change 10*M < 23*n at hrough
  change M ≤ H+10*(E+1) at hmax
  have hE := sqrt_small hn hrough
  have hcross := front_three_catchup hf h0 h1 t hmin
  have htot := total_upper hf h0 h1 t
  change (t:ℚ) ≤ 2*(H:ℚ)/3 + E + 5*(M:ℚ)/48 + 5 at htot
  change H ≤ R+12*E at hcross
  have htq : (t:ℚ)+1=n := by exact_mod_cast ht
  have hcrossq : (H:ℚ) ≤ R+12*(E:ℚ) := by exact_mod_cast hcross
  have hEq : 336*(E:ℚ) < n := by exact_mod_cast hE
  have hroughq : 10*(M:ℚ) < 23*(n:ℚ) := by exact_mod_cast hrough
  have hnq : (262145:ℚ) ≤ n := by exact_mod_cast hn
  have hmaxq : (M:ℚ) ≤ H+10*((E:ℚ)+1) := by exact_mod_cast hmax
  have hhigh : n < H ∧ n < R := by
    by_contra! hh
    have cmp : H ≤ n+12*E := by omega
    have cmpq : (H:ℚ) ≤ n+12*(E:ℚ) := by exact_mod_cast cmp
    linarith
  refine ⟨hhigh.1,hhigh.2,?_⟩
  by_contra! hh
  have hdis := disjoint_lower hf (by omega : 0 < n) hh
  change (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15 ≤ t+7 at hdis
  have hMnew : 100*(M:ℚ) < 144*(n:ℚ) := by linarith
  have hf7 := sevenBound hf h0 h1 t
  have h7q : 100*(F:ℚ) ≤ 26*(M:ℚ)+30000 := by exact_mod_cast hf7
  have hf5 := five_gate_budget hf h0 h1 (by omega : 0 < n) hh
  change (n:ℚ)/15-4 ≤ 17*(M:ℚ)/400+5+(F:ℚ)/105+4+(M:ℚ)/1000 at hf5
  linarith

theorem no_late_fixed {n : ℕ} (hn : 262145 ≤ n) : a n ≠ n := by
  let t := n-1
  let k := n-3
  let M := peak seq t
  have hk : k+2=t := by dsimp [k,t];omega
  have ht : t+1=n := by dsimp [t];omega
  have hmin : 262144 ≤ M := le_trans (by omega : 262144 ≤ t) (time_le_peak canonical_good t)
  have hcan : a n = seq (k+2) := by rw [hk,←canonical_eq,ht]
  obtain ⟨p,hp,hd,_,he⟩ := control_exists canonical_good k
  rw [hk] at he
  have hout : a n = front seq t p := hcan.trans (by simpa only [hk] using he)
  obtain ⟨h2,h3,h5⟩ := separated_fronts canonical_good rfl rfl hn
  obtain ⟨hM,_,h7⟩ := front_record_bounds canonical_good rfl rfl hn
  change 10*M < 23*n at hM
  intro hfix
  have eqF : front seq t p = n := hout.symm.trans hfix
  by_cases h : p < 11
  · have hh : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
    change n < front seq t 2 at h2
    change n < front seq t 3 at h3
    change front seq t 5 < n at h5
    change front seq t 7 < n at h7
    rcases hh with rfl|rfl|rfl|rfl <;> omega
  · obtain ⟨q,hq,_,hqv⟩ := gate_power (canonical_good.positive _) hp hd
    have hpow : 2^(p-1) ≤ M := (Nat.pow_le_pow_left hq.two_le _).trans
      ((Nat.le_of_dvd (canonical_good.positive _) hqv).trans
        (val_le_peak (by omega : k+1 < t)))
    have hh := large_front_lt canonical_good rfl rfl hn hM hmin hp (by omega) hpow
    omega

end A430

/- MediumGate -/
namespace A430
open Finset

private theorem medium_gate_size {p M : ℕ} (hm : 16384 ≤ M) (hp : 2^(p-1) ≤ M) :
    8*p ≤ M.sqrt := by
  apply Nat.le_sqrt.mpr
  by_cases h : p ≤ 16
  · exact (Nat.mul_self_le_mul_self (by omega : 8*p ≤ 128)).trans (by omega)
  · have hh (k : ℕ) (hk : 17 ≤ k) : 64*k^2 ≤ 2^(k-1) := by
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [show k+1-1=(k-1)+1 by omega, pow_succ (2:ℕ) (k-1)]
        nlinarith [Nat.mul_le_mul_right k hk]
    nlinarith [hh p (by omega)]

private theorem medium_crude {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n : ℕ} (hn : 16385 ≤ n) : 10*peak f (n-1) < 27*n := by
  let t := n-1
  let M := peak f t
  have hmin : n-1 ≤ M := time_le_peak hf t
  obtain ⟨p,hp,hpow,hpass,hpeak⟩ := record_control hf h0 h1 (by dsimp [t];omega : 3 ≤ t)
  have hs := medium_gate_size (by omega : 16384 ≤ M) hpow
  have hfront : front f t 2 ≤ 2*n := by
    simpa only [t,show n-1+1=n by omega] using (front_le_mul f hf t (p := 2) (by decide))
  have hE : 128 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsq := Nat.sqrt_le M
  have hsmall : 128*M.sqrt ≤ M := (Nat.mul_le_mul_right _ hE).trans hsq
  change M ≤ front f t 2 + 2*p*(M.sqrt+1) at hpeak
  have hmul := Nat.mul_le_mul_right (M.sqrt+1) hs
  change 10*M < 27*n
  nlinarith only [hpeak,hfront,hmul,hsq,hsmall,hn]

private theorem medium_high_front {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n t p : ℕ} (hn : 16385 ≤ n) (hu : n ≤ 262144) (hM : 10*peak f t < 27*n)
    (hp : p.Prime) (hb : 11 ≤ p) (hpow : 2^(p-1) ≤ peak f t) : front f t p < n := by
  by_contra! hF
  let M := peak f t
  let P := belowPrimes p
  let A := (highGates M p).card
  let e := P.card
  have hfit := wheel_high hf h0 h1 t hp (by omega : 3 ≤ p) le_rfl (by omega : 0 < n) hF
  have hcount : ((wheel p n P).card : ℚ) ≤ A := by exact_mod_cast hfit
  have hcard := abs_le.mp (wheel_estimate p n P hp.pos (by omega)
    (fun q h => (below_mem.mp h).2))
  have hd := below_density p hp.two_le
  have hpq : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hdq : density P * ((p:ℚ)-1) ≥ 1 := by simpa [P,mul_comm] using hd
  have h1p : (1:ℚ) ≤ p := by exact_mod_cast hp.pos
  have hv : (n:ℚ)/(p:ℚ)*density P ≤ A + (2:ℚ)^e := by
    dsimp only [e]
    linarith [hcard.1]
  have hv2 : (n:ℚ)*density P ≤ (p:ℚ)*(A+(2:ℚ)^e) := by
    have := mul_le_mul_of_nonneg_right hv hpq.le
    field_simp at this
    linarith
  have vv := mul_le_mul_of_nonneg_right hv2 (sub_nonneg.mpr h1p)
  have vv' := mul_le_mul_of_nonneg_left hdq (show 0 ≤ (n:ℚ) by positivity)
  have hrough : n ≤ p*(p-1)*(A+2^e+2) := by
    have he' : (n:ℚ) ≤ (p:ℚ)*((p:ℚ)-1)*(A+(2:ℚ)^e) := by nlinarith
    have hc : (n:ℚ) ≤ (p:ℚ)*((p-1:ℕ):ℚ)*(A+(2:ℚ)^e) := by
      rw [Nat.cast_sub hp.pos,Nat.cast_one]
      exact he'
    have ha : n ≤ p*(p-1)*(A+2^e) := by exact_mod_cast hc
    exact ha.trans (Nat.mul_le_mul_left _ (by omega))
  have hgate := high11_scaled M p hb
  have hga : 1000*2^(p-11)*A ≤ M := by
    have h : (1000:ℚ) * 2^(p-11)*(A:ℚ) ≤ M := by dsimp [A];linarith [hgate]
    exact_mod_cast h
  have hmax : p ≤ 20 := by
    by_contra! hh
    have hz := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 20 ≤ p-1)
    change 1048576 ≤ 2^(p-1) at hz
    omega
  have hcases : p=11 ∨ p=13 ∨ p=17 ∨ p=19 := by
    interval_cases p <;> norm_num at *
  change 10*M < 27*n at hM
  change 2^(p-1) ≤ M at hpow
  have he : e = ((Finset.range p).filter Nat.Prime).card := rfl
  rcases hcases with rfl|rfl|rfl|rfl
  · have hnum : ((Finset.range 11).filter Nat.Prime).card = 4 := by decide
    rw [hnum] at he
    rw [he] at hrough
    norm_num at hga hpow hrough
    omega
  · have hnum : ((Finset.range 13).filter Nat.Prime).card = 5 := by decide
    rw [hnum] at he
    rw [he] at hrough
    norm_num at hga hpow hrough
    omega
  · have hnum : ((Finset.range 17).filter Nat.Prime).card = 6 := by decide
    rw [hnum] at he
    rw [he] at hrough
    norm_num at hga hpow hrough
    omega
  · have hnum : ((Finset.range 19).filter Nat.Prime).card = 7 := by decide
    rw [hnum] at he
    rw [he] at hrough
    norm_num at hga hpow hrough
    omega

theorem medium_gate_bounds {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n : ℕ} (hn : 16385 ≤ n) (hu : n≤262144) :
    let t := n-1
    10*peak f t < 27*n ∧ front f t 7 < n ∧ front f t 5 < peak f t ∧
    ∀ p : ℕ, p.Prime → 11 ≤ p → 2^(p-1) ≤ peak f t → front f t p < n := by
  let t := n-1
  let M := peak f t
  let F := front f t 7
  have hmin : n-1 ≤ M := time_le_peak hf t
  have hm : 10*M < 27*n := medium_crude hf h0 h1 hn
  have h7 := sevenBound hf h0 h1 t
  change 100*F ≤ 26*M + 30000 at h7
  have h7n : F < n := by omega
  refine ⟨hm,h7n,?_,fun p hp hb hpow => medium_high_front hf h0 h1 hn hu hm hp hb hpow⟩
  by_contra! hh
  have hmpos : 0 < M := by omega
  have hb := five_gate_budget hf h0 h1 hmpos hh
  change (M:ℚ)/15-4 ≤ 17*(M:ℚ)/400+5+(F:ℚ)/105+4+(M:ℚ)/1000 at hb
  have h7q : 100*(F:ℚ) ≤ 26*(M:ℚ)+30000 := by exact_mod_cast h7
  have hmq : (16384:ℚ) ≤ M := by exact_mod_cast (show 16384 ≤ M by omega)
  linarith

end A430

/- MediumAnchor -/
namespace A430
open Finset

open Classical in
structure MediumAnchor (f : ℕ → ℕ) : Prop where
  crossing : front f 16384 2 ≤ front f 16384 3
  peak_before : peak f 16384 < front f 16384 2
  seven : 5000 ≤ front f 16384 7
  squares : 110 ≤ ((seen f 16383).filter IsSquare).card

theorem medium_large_outputs {f : ℕ → ℕ} (hf : GoodSeq f) (ha : MediumAnchor f)
    {t : ℕ} (ht : 16384 ≤ t) :
    ((seen f t).filter fun x => front f t 2 < x).card + 110 ≤ (peak f t).sqrt := by
  classical
  let T := (seen f 16383).filter IsSquare
  let Sq := squaresUpTo (peak f t)
  let U := (seen f t).filter fun x => front f t 2 < x
  have hT : T ⊆ Sq := by
    intro x hx
    obtain ⟨hx,hq⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_seen_iff.mp hx
    exact mem_squaresUpTo (hf.positive _) (val_le_peak (by omega : j < t)) hq
  have hlarge {j : ℕ} (hj : f j ∈ U) : 16384 ≤ j := by
    by_contra! h
    have hp := val_le_peak (f:=f) h
    have hF := front_mono (f:=f) (by decide : 0<2) ht
    have hhigh := (mem_filter.mp hj).2
    have hc := ha.peak_before
    omega
  have hc : U.card ≤ (Sq\T).card := by
    apply count_outputs_le hf (filter_subset ..)
    · intro h; have := hlarge h; omega
    · intro h; have := hlarge h; omega
    · intro k hk hv
      have hk0 := hlarge hv
      apply mem_sdiff.mpr
      constructor
      · apply mem_squaresUpTo (hf.positive _) (val_le_peak (by omega : k+1 < t))
        apply square_of_odd_count (hf.positive _).ne'
        intro hgate
        have hle := output_le_front hf Nat.prime_two hgate
        exact (not_lt_of_ge (hle.trans (front_mono (by decide : 0<2) hk.le))) (mem_filter.mp hv).2
      · intro h
        obtain ⟨j,hj,he⟩ := mem_seen_iff.mp (mem_filter.mp h).1
        have hki := hf.injective he
        omega
  have hSq := squares_count (peak f t)
  have hcs := card_le_card hT
  have ht0 : 110 ≤ T.card := ha.squares
  rw [card_sdiff_of_subset hT] at hc
  change U.card+110 ≤ (peak f t).sqrt
  dsimp only [Sq] at hc hcs
  omega

theorem medium_record_control {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0 = 1) (h1 : f 1 = 2)
    (ha : MediumAnchor f) {t : ℕ} (ht : 16384 ≤ t) :
    ∃ p : ℕ, p.Prime ∧ 2^(p-1) ≤ peak f t ∧ peak f t < front f t p ∧
      peak f t ≤ front f t 2 + 2*p*((peak f t).sqrt-110+1) := by
  let M := peak f t
  let H := front f t 2
  have htM : t ≤ M := time_le_peak hf t
  obtain ⟨i,hi,hr⟩ := peak_attained (f := f) (by omega : 0 < t)
  have h2 : 2 ≤ i := by
    by_contra! hh
    interval_cases i <;> simp_all [M] <;> omega
  obtain ⟨k,hk⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
  subst i
  obtain ⟨p,hp,hd,hy,_⟩ := control_exists hf k
  obtain ⟨q,hq,hqv,hqd⟩ := gate_power (hf.positive _) hp hd
  have hpow : 2^(p-1) ≤ M := (Nat.pow_le_pow_left hq.two_le _).trans
    ((Nat.le_of_dvd (hf.positive _) hqd).trans (val_le_peak (by omega : k+1 < t)))
  have hpass : M < front f t p := by
    simpa only [hr,M] using control_passed hf hi hp hd hy
  refine ⟨p,hp,hpow,hpass,?_⟩
  by_cases hMH : M ≤ H
  · change M ≤ H + _
    omega
  let d := 2*p
  have hdp : 0 < d := Nat.mul_pos (by decide) hp.pos
  have sub : multi H d ⊆ multi M d := by
    intro x hx
    obtain ⟨h,hn,hh⟩ := mem_multi.mp hx
    exact mem_multi.mpr ⟨by omega,hn,hh⟩
  have ins : multi M d \ multi H d ⊆ (seen f t).filter fun x => H < x := by
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hv,hz,hdv⟩ := mem_multi.mp hm
    have hgt : H < x := by
      by_contra! hb
      exact hn (mem_multi.mpr ⟨hb,hz,hdv⟩)
    exact mem_filter.mpr ⟨earlier_multiple hp.pos (by omega) ((dvd_mul_left p 2).trans hdv)
      (hv.trans_lt hpass),hgt⟩
  have hc := (card_le_card ins).trans (show ((seen f t).filter fun x => front f t 2 < x).card ≤ (peak f t).sqrt-110 by
    have := medium_large_outputs hf ha ht; omega)
  rw [card_sdiff_of_subset sub,multi_card,multi_card] at hc
  change M/d-H/d ≤ M.sqrt-110 at hc
  have hb : M/d ≤ H/d + (M.sqrt-110) := by omega
  have h1' := Nat.mul_le_mul_left d hb
  rw [Nat.mul_add] at h1'
  have h2' := Nat.mul_div_le H d
  have h3' := Nat.lt_mul_div_succ M hdp
  change M ≤ H + d*(M.sqrt-110+1)
  rw [Nat.mul_add,Nat.mul_one] at h3' ⊢
  omega


end A430

/- MediumResidue -/
namespace A430
open Finset

private def prefixUnits (x : ℚ) : ℚ :=
  ∑ r ∈ units30, (⌈(x-(r:ℚ))/30⌉ : ℤ)

private theorem prefixUnits_close (x : ℚ) :
    8*x/30-1 ≤ prefixUnits x ∧ prefixUnits x ≤ 8*x/30+1 := by
  let q : ℤ := ⌊x/30⌋
  let v : ℚ := x-30*q
  have v0 : 0 ≤ v := by dsimp [v,q]; linarith [Int.floor_le (x/30)]
  have v30 : v < 30 := by dsimp [v,q]; linarith [Int.lt_floor_add_one (x/30)]
  let m := ⌈v⌉
  have hm0 : 0 ≤ m := Int.ceil_nonneg v0
  have hm30 : m ≤ 30 := Int.ceil_le.mpr (by simpa using v30.le)
  let m' : Fin 31 := ⟨m.toNat, by omega⟩
  have hm : (m'.val : ℤ) = m := by simp [m',Int.toNat_of_nonneg hm0]
  let S := units30.filter fun r => r < m'.val
  have hs : prefixUnits x = 8*q + (S.card : ℚ) := by
    have hterm (r : ℕ) (hr : r ∈ units30) :
        (⌈(x-(r:ℚ))/30⌉ : ℤ) = q + if r < m'.val then 1 else 0 := by
      have hrr : (r:ℚ)<30 := by exact_mod_cast (units30_props r hr).1
      have hxx : (x-(r:ℚ))/30 = (v-r)/30 + q := by dsimp [v]; ring
      rw [hxx, Int.ceil_add_intCast, add_comm]
      congr 1
      by_cases h : r < m'.val
      · rw [if_pos h, Int.ceil_eq_iff]
        have hh : (r:ℤ) < m := by omega
        change (r:ℤ) < ⌈v⌉ at hh
        have := Int.lt_ceil.mp hh
        push_cast at *
        constructor <;> linarith
      · rw [if_neg h, Int.ceil_eq_iff]
        have hh : m ≤ (r:ℤ) := by omega
        have := Int.ceil_le.mp hh
        push_cast at *
        constructor <;> linarith
    calc
      prefixUnits x = ∑ r ∈ units30, ((q:ℚ)+(if r < m'.val then 1 else 0)) := by
        apply sum_congr rfl
        intro r hr
        rw [hterm r hr]
        split_ifs <;> push_cast <;> rfl
      _ = _ := by simp [Finset.sum_add_distrib, S, show units30.card = 8 by decide, Finset.sum_boole]
  have tab : ∀ j : Fin 31, let s := (units30.filter fun r => r < j.val).card
      8*j.val ≤ 30*(s+1) ∧ 30*s+8 ≤ 8*j.val+30 := by decide +kernel
  obtain ⟨al,ar⟩ := tab m'
  change 8*m'.val ≤ 30*(S.card+1) at al
  change 30*S.card+8 ≤ 8*m'.val+30 at ar
  have al' : 8*(m'.val:ℚ) ≤ 30*((S.card:ℚ)+1) := by exact_mod_cast al
  have ar' : 30*(S.card:ℚ)+8 ≤ 8*(m'.val:ℚ)+30 := by exact_mod_cast ar
  have hm' : (m'.val:ℚ) = (m:ℚ) := by exact_mod_cast hm
  rw [hm'] at al' ar'
  have lo := Int.le_ceil v
  have hi := Int.ceil_lt_add_one v
  rw [hs]
  dsimp [m,v] at *
  constructor <;> linarith

private theorem residue_prefix_diff (L U d r : ℕ) (hd : 0 < d) (hLU : L ≤ U) :
    ((residueBlock L U (d*30) (d*r)).card:ℚ) =
      (⌈(((U:ℚ)/d)-r)/30⌉:ℤ) - (⌈(((L:ℚ)/d)-r)/30⌉:ℤ) := by
  have hd0 : 0 < d*30 := by omega
  have hc := Nat.Ico_filter_modEq_card L U hd0 (d*r)
  change ((residueBlock L U (d*30) (d*r)).card:ℤ) = _ at hc
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have he (u : ℕ) : ((u:ℚ)-(d*r:ℕ))/(d*30:ℕ) = (((u:ℚ)/d)-r)/30 := by
    push_cast
    field_simp
  rw [he L,he U] at hc
  have hh : (((L:ℚ)/d)-r)/30 ≤ (((U:ℚ)/d)-r)/30 := by gcongr
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hh))] at hc
  exact_mod_cast hc

private theorem scaledClass_card_two (L U : ℕ) (hLU : L ≤ U) (t : ValTriple) :
    ((U : ℚ) - L) * (8 / ((scaleOf t : ℚ) * 30)) - 2 ≤ (scaledClass L U t).card := by
  let d := scaleOf t
  have hc : (scaledClass L U t).card =
      ∑ r ∈ units30, (residueBlock L U (d*30) (d*r)).card := by
    refine card_biUnion ?_
    intro r hr s hs hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    have h' := Nat.ModEq.mul_left_cancel' (scales_positive t).ne' h
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (units30_props r hr).1,
      Nat.mod_eq_of_lt (units30_props s hs).1] using h'
  rw [hc,Nat.cast_sum]
  have heq : (∑ r ∈ units30, ((residueBlock L U (d*30) (d*r)).card:ℚ)) =
      ∑ r ∈ units30, (((⌈(((U:ℚ)/d)-r)/30⌉:ℤ):ℚ) - ((⌈(((L:ℚ)/d)-r)/30⌉:ℤ):ℚ)) := by
    apply sum_congr rfl
    intro r _
    exact_mod_cast residue_prefix_diff L U d r (scales_positive t) hLU
  rw [heq]
  rw [Finset.sum_sub_distrib]
  change ((U:ℚ)-L)*(8/((d:ℚ)*30))-2 ≤ prefixUnits ((U:ℚ)/d) - prefixUnits ((L:ℚ)/d)
  have he : ((U:ℚ)-L)*(8/((d:ℚ)*30)) = 8*((U:ℚ)/d)/30-8*((L:ℚ)/d)/30 := by ring
  rw [he]
  linarith [(prefixUnits_close ((U:ℚ)/d)).1,(prefixUnits_close ((L:ℚ)/d)).2]

theorem medium_cleanUnion_card_lower (L U : ℕ) (hLU : L ≤ U) :
    ((U : ℚ) - L) * (3461/20250) - 92 ≤ (cleanUnion L U).card := by
  have hc : (cleanUnion L U).card = ∑ t ∈ cleanTriples, (scaledClass L U t).card := by
    refine card_biUnion ?_
    intro t ht s hs hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact (triple_values (scaledClass_quotient hx)).1.symm.trans
      (triple_values (scaledClass_quotient hy)).1
  rw [hc, Nat.cast_sum]
  have hsum := sum_le_sum (s := cleanTriples) (fun t _ => scaledClass_card_two L U hLU t)
  have hden : (∑ t ∈ cleanTriples, (8 : ℚ) / ((scaleOf t : ℚ) * 30)) = 3461/20250 := by decide +kernel
  have hcard : cleanTriples.card = 46 := by decide +kernel
  simpa [sum_sub_distrib, ← mul_sum, hden, hcard, show (46 : ℚ)*2=92 by norm_num] using hsum

theorem medium_safe3_count (L U : ℕ) (hLU : L ≤ U) :
    U-L ≤ 6*(((Ico L U).filter safe3).card + 92 + U.sqrt.sqrt) := by
  have hsimple := card_le_card (cleanUnion_sdiff_subset L U)
  have hu : (cleanUnion L U).card ≤ ((Ico L U).filter safe3).card + (fourthExceptions L U).card := by
    exact (card_le_card_sdiff_add_card (s := cleanUnion L U) (t := fourthExceptions L U)).trans
      (Nat.add_le_add_right hsimple _)
  have hu' : ((cleanUnion L U).card : ℚ) ≤ ((Ico L U).filter safe3).card + ((fourthExceptions L U).card : ℚ) := by exact_mod_cast hu
  have hlen : (L : ℚ) ≤ U := by exact_mod_cast hLU
  have hq := fourthExceptions_bound L U hLU
  have hlow := medium_cleanUnion_card_lower L U hLU
  have hint : (U : ℚ)-L ≤ 6*((((Ico L U).filter safe3).card : ℚ) + 92 + U.sqrt.sqrt) := by linarith
  rw [← Nat.cast_sub hLU] at hint
  exact_mod_cast hint


end A430

/- MediumCross -/
namespace A430
open Finset
private theorem mid_odd3_block_upper (L R : ℕ) (hle : L ≤ R) :
    6*(residueBlock L R 6 3).card ≤ R-L+6 := by
  have h := (residueBlock_bounds L R 6 3 (by decide) hle).2
  have h' : 6*((residueBlock L R 6 3).card : ℚ) ≤ (R:ℚ)-L+6 := by norm_num at h; linarith
  rw [← Nat.cast_sub hle] at h'
  exact_mod_cast h'

private theorem mid_clean_next {f : ℕ → ℕ} (hf : GoodSeq f) (k : ℕ) (hs : safe3 (f (k+1)))
    (hcross : front f (k+2) 3 < front f (k+2) 2) :
    f (k+2) = front f (k+2) 3 ∧ f (k+2) % 6 = 3 := by
  obtain ⟨p,hp,hd,hy,hfnt⟩ := control_exists hf k
  have hpc := hs.2.2 p hp hd
  have h3p : Nat.Prime 3 := by decide
  have hft : f (k+2) = front f (k+2) 3 := by
    rcases hpc with rfl|rfl
    · have := output_le_front hf h3p hs.2.1
      omega
    · exact hfnt
  refine ⟨hft,?_⟩
  obtain ⟨hz,h3,hnew⟩ := (front_spec f (k+2) (p:=3) (by decide)).1
  have hodd : ¬2 ∣ front f (k+2) 3 := fun h =>
    (not_le_of_gt hcross) ((front_spec f (k+2) (p:=2) (by decide)).2 ⟨hz,h,hnew⟩)
  rw [hft]
  omega

theorem medium_three_catchup {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (_h1 : f 1=2)
    (ha : MediumAnchor f) {t : ℕ} (ht : 16384 ≤ t) :
    front f t 2 ≤ front f t 3 + 6*((peak f t).sqrt-110+94+(front f t 2).sqrt.sqrt) := by
  classical
  let H := front f t 2
  let R := front f t 3
  let E := (peak f t).sqrt
  change H ≤ R + 6*(E-110+94+H.sqrt.sqrt)
  by_cases hHR : H ≤ R
  · omega
  let S := (range (t+1)).filter (fun s => front f s 2 ≤ front f s 3)
  have hseed : 16384 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),ha.crossing⟩
  have sn : S.Nonempty := ⟨_,hseed⟩
  let s := S.max' sn
  obtain ⟨hsi,hsc⟩ := mem_filter.mp (S.max'_mem sn)
  have hst : s ≤ t := by have := mem_range.mp hsi; omega
  change front f s 2 ≤ front f s 3 at hsc
  let L := front f s 2
  have hLR : L ≤ R := hsc.trans (front_mono (by decide) hst)
  have hLH : L ≤ H := front_mono (by decide) hst
  have hlpos : 0 < L := (front_spec f s (p:=2) (by decide)).1.1
  have hlast {j : ℕ} (h1j : s < j) (h2j : j ≤ t) : front f j 3 < front f j 2 := by
    by_contra! h
    have hm : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
    have hle : j ≤ s := S.le_max' j hm
    omega
  let G := (Ico L H).filter safe3
  let A := (seen f s).filter fun x => L < x
  let V := residueBlock L R 6 3
  let J := (range t).filter fun i => f (i+1) ∈ V
  have hcover : G ⊆ (A ∪ {f (t-1)}) ∪ J.image f := by
    intro x hx
    obtain ⟨hmem,hclean⟩ := mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hmem
    obtain ⟨i,hi,rfl⟩ := mem_seen_iff.mp (earlier_multiple (by decide) (hlpos.trans_le hlo) hclean.1 hhi)
    by_cases hb : i < s
    · have his : f i ∈ seen f s := mem_seen_iff.mpr ⟨i,hb,rfl⟩
      have hne : L ≠ f i := by
        intro h
        apply (front_spec f s (p:=2) (by decide)).1.2.2
        change L ∈ seen f s
        simpa only [h] using his
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨his,lt_of_le_of_ne hlo hne⟩))
    by_cases hend : i+1 = t
    · have he : i=t-1 := by omega
      exact mem_union_left _ (mem_union_right _ (by simp [he]))
    have hit : i+1 < t := by omega
    have hip : 0 < i := by
      by_contra! h
      have hI : i=0 := by omega
      have hd := hclean.1
      simp [hI,h0] at hd
    let k := i-1
    have hk : k+1=i := by dsimp [k]; omega
    have hk2 : k+2=i+1 := by omega
    have hft := mid_clean_next hf k (hk.symm ▸ hclean) (hk2.symm ▸ hlast (by omega) hit.le)
    rw [hk2] at hft
    have h3s := (front_spec f (i+1) (p:=3) (by decide)).1
    have hpast := front_mono (f:=f) (p:=3) (by decide) (show s ≤ i + 1 by omega)
    have hu := front_mono (f:=f) (p:=3) (by decide) hit.le
    have hne : f (i+1) ≠ R := by
      intro h
      exact (front_spec f t (p:=3) (by decide)).1.2.2 (mem_seen_iff.mpr ⟨i+1,hit,h⟩)
    have hV : f (i+1) ∈ V := mem_filter.mpr ⟨mem_Ico.mpr ⟨hsc.trans (hft.1.symm ▸ hpast),
      lt_of_le_of_ne (hft.1.symm ▸ hu) hne⟩,hft.2⟩
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hV⟩,rfl⟩)
  have hs0 : 16384 ≤ s := S.le_max' 16384 hseed
  have has := medium_large_outputs hf ha hs0
  have hm := Nat.sqrt_le_sqrt (peak_mono (f:=f) hst)
  have hA : A.card ≤ E-110 := by
    change A.card+110 ≤ (peak f s).sqrt at has
    dsimp [E]; omega
  have hinj : Function.Injective (fun i => f (i+1)) := fun i j h => by have := hf.injective h; omega
  have hJV : J.image (fun i => f (i+1)) ⊆ V := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  have hJ := card_le_card hJV
  rw [card_image_of_injective _ hinj] at hJ
  have hg : G.card ≤ A.card+1+V.card := by
    have hc := (card_le_card hcover).trans (card_union_le _ _)
    have hca := card_union_le A {f (t-1)}
    have hci := (card_image_le (s:=J) (f:=f))
    simp only [card_singleton] at hca
    omega
  have hsieve : H-L ≤ 6*(G.card+92+H.sqrt.sqrt) := medium_safe3_count L H hLH
  have hodd : 6*V.card ≤ R-L+6 := mid_odd3_block_upper L R hLR
  omega

end A430

/- MediumDisjoint -/
namespace A430
open Finset
theorem medium_disjoint_lower {f : ℕ → ℕ} (hf : GoodSeq f) {t n : ℕ}
    (ha : MediumAnchor f) (ht0 : 16384 ≤ t) (hn : 0 < n) (hF : n ≤ front f t 5) :
    let H := front f t 2
    let R := front f t 3
    (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15+180 ≤ t + 7 := by
  let H := front f t 2
  let R := front f t 3
  have hH : 0 < H := (front_spec f t (p := 2) (by decide)).1.1
  have hR : 0 < R := (front_spec f t (p := 3) (by decide)).1.1
  let W2 := wheel 2 H (belowPrimes 2)
  let W3 := wheel 3 R (belowPrimes 3)
  let W5 := wheel 5 n (belowPrimes 5)
  have d23 : Disjoint W2 W3 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hR Nat.prime_two (by decide) (by decide) hb (wheel_dvd (by decide) hH ha))
  have d25 : Disjoint W2 W5 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hn Nat.prime_two (by decide) (by decide) hb (wheel_dvd (by decide) hH ha))
  have d35 : Disjoint W3 W5 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hn Nat.prime_three (by decide) (by decide) hb (wheel_dvd (by decide) hR ha))
  have hsub : W2 ∪ W3 ∪ W5 ⊆ seen f t := union_subset
    (union_subset (wheel_seen (by decide) hH le_rfl) (wheel_seen (by decide) hR le_rfl))
    (wheel_seen (by decide) hn hF)
  let W7 := wheel 7 5000 (belowPrimes 7)
  have h7t := wheel_seen (f:=f) (t:=t) (P:=belowPrimes 7) (by decide : 0<7) (by decide : 0<5000)
    (ha.seven.trans (front_mono (by decide) ht0))
  have hx {p : ℕ} {Y : Finset ℕ} (hp : p.Prime) (hplt : p<7) (hY : ∀ x∈Y, p∣x) : Disjoint Y W7 := by
    refine disjoint_left.mpr ?_
    intro x hy hw
    have hnd : ¬p∣7 := fun h => (Nat.ne_of_lt hplt) ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    exact wheel_avoids (by decide : 0<7) (by decide : 0<5000) hp (below_mem.mpr ⟨hplt,hp⟩) hnd hw (hY x hy)
  have hd7 : Disjoint (W2∪W3∪W5) W7 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
     ⟨hx Nat.prime_two (by decide) (fun _ h => wheel_dvd (by decide) hH h),
      hx Nat.prime_three (by decide) (fun _ h => wheel_dvd (by decide) hR h)⟩,
      hx (by decide : Nat.Prime 5) (by decide) (fun _ h => wheel_dvd (by decide) hn h)⟩
  have h7 := (abs_le.mp (wheel_estimate 7 5000 (belowPrimes 7) (by decide) (by decide)
    (fun q h => (below_mem.mp h).2))).1
  have hD : density (belowPrimes 7) = (4:ℚ)/15 := by decide +kernel
  have hC : (2:ℚ)^(belowPrimes 7).card = 8 := by decide +kernel
  change -(2:ℚ)^(belowPrimes 7).card ≤ (W7.card:ℚ) - (5000:ℚ)/7*density (belowPrimes 7) at h7
  rw [hD,hC] at h7
  have hc := card_le_card (union_subset hsub h7t)
  rw [card_union_of_disjoint hd7,card_union_of_disjoint (disjoint_union_left.mpr ⟨d25,d35⟩),
    card_union_of_disjoint d23,seen_card hf] at hc
  have hc' : (W2.card:ℚ)+W3.card+W5.card+W7.card ≤ t := by exact_mod_cast hc
  dsimp only [W2,W3,W5] at hc'
  have h2 := (abs_le.mp (small_wheels H hH).1).1
  have h3 := (abs_le.mp (small_wheels R hR).2.1).1
  have h5 := (abs_le.mp (small_wheels n hn).2.2.1).1
  change (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15+180 ≤ t + 7
  linarith


end A430

/- MediumLimit -/
namespace A430
open OMA.S_oeis_a356430

theorem medium_separated {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    (ha : MediumAnchor f) {n : ℕ} (hn : 16385 ≤ n) (hu : n≤262144) :
    let t := n-1
    n < front f t 2 ∧ n < front f t 3 ∧ front f t 5 < n := by
  let t := n-1
  let H := front f t 2
  let R := front f t 3
  let M := peak f t
  let E := M.sqrt
  have ht : t+1=n := by dsimp [t]; omega
  have ht0 : 16384 ≤ t := by omega
  have htq : (t:ℚ)+1=n := by exact_mod_cast ht
  have htM : t ≤ M := time_le_peak hf t
  obtain ⟨hrough,h7,h5,hhp⟩ := medium_gate_bounds hf h0 h1 hn hu
  change 10*M<27*n at hrough
  change front f t 5 < M at h5
  obtain ⟨p,hp,hpow,hpass,hpeak⟩ := medium_record_control hf h0 h1 ha ht0
  have hp3 : p ≤ 3 := by
    by_contra! hc
    by_cases hb : 11 ≤ p
    · have hsmall := hhp p hp hb hpow
      change front f t p < n at hsmall
      change M < front f t p at hpass
      omega
    · have hc : p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
      rcases hc with rfl|rfl
      · change M < front f t 5 at hpass; omega
      · change M < front f t 7 at hpass; change front f t 7 < n at h7; omega
  have hE : 110 ≤ E := Nat.le_sqrt.mpr (by omega)
  have hmax : M ≤ H+6*(E-110+1) := hpeak.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show 2*p ≤ 6 by omega)) _)
  have hm' : M+654 ≤ H+6*E := by omega
  have hmaxq : (M:ℚ)+654 ≤ H+6*(E:ℚ) := by exact_mod_cast hm'
  have hHH : H ≤ 2*n := by simpa only [H,ht] using (front_le_mul f hf t (p:=2) (by decide))
  have hHHq : (H:ℚ) ≤ 2*(n:ℚ) := by exact_mod_cast hHH
  have hqd : H.sqrt.sqrt ≤ 27 := by
    have htmp : H ≤ 524288 := by omega
    have hh : H.sqrt < 725 := Nat.sqrt_lt.mpr (by omega)
    have hh' : H.sqrt.sqrt < 28 := Nat.sqrt_lt.mpr (by omega)
    omega
  have hcross := medium_three_catchup hf h0 h1 ha ht0
  change H ≤ R+6*(E-110+94+H.sqrt.sqrt) at hcross
  have hcrossq : (H:ℚ) ≤ R+6*(E:ℚ)+66 := by
    exact_mod_cast (show H ≤ R+6*E+66 by omega)
  have hEs : E*E ≤ M := Nat.sqrt_le M
  have hEsq : (E:ℚ)*(E:ℚ) ≤ M := by exact_mod_cast hEs
  have hsmallE : 74*E ≤ n := by
    by_contra! hc
    have hs := Nat.mul_self_le_mul_self hc.le
    have hl := Nat.mul_le_mul_left n hn
    nlinarith only [hs,hl,hEs,hrough]
  have hsmallEq : 74*(E:ℚ) ≤ n := by exact_mod_cast hsmallE
  have hnq : (16385:ℚ) ≤ n := by exact_mod_cast hn
  have htot := total_upper hf h0 h1 t
  change (t:ℚ) ≤ 2*(H:ℚ)/3 + E + 5*(M:ℚ)/48 + 5 at htot
  have hlarge : n < H ∧ n < R := by
    by_contra! h
    have cmp : H ≤ n+6*E+66 := by omega
    have cmpq : (H:ℚ) ≤ n+6*(E:ℚ)+66 := by exact_mod_cast cmp
    linarith
  refine ⟨hlarge.1,hlarge.2,?_⟩
  by_contra! hh
  have hdis := medium_disjoint_lower hf ha ht0 (by omega : 0 < n) hh
  change (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15 +180 ≤ t+7 at hdis
  let F := front f t 7
  have hse := sevenBound hf h0 h1 t
  have h7q : 100*(F:ℚ) ≤ 26*(M:ℚ)+30000 := by exact_mod_cast hse
  have hgate := five_gate_budget hf h0 h1 (by omega : 0 < n) hh
  change (n:ℚ)/15-4 ≤ 17*(M:ℚ)/400+5+(F:ℚ)/105+4+(M:ℚ)/1000 at hgate
  have hm0 : (0:ℚ) ≤ M := by positivity
  have he1 : 100*(n:ℚ) ≤ 69*(M:ℚ)+23800 := by linarith only [hm0,h7q,hgate]
  have he2 : (M:ℚ)+16000 ≤ 225*(E:ℚ) := by linarith only [hm0,he1,hmaxq,hcrossq,hdis,htq]
  nlinarith only [hEsq,he2,sq_nonneg (2*(E:ℚ)-225)]

theorem no_medium_fixed (ha : MediumAnchor seq) {n : ℕ} (hn : 16385 ≤ n) (hu : n≤262144) : a n ≠ n := by
  let t := n-1
  let k := n-3
  have hk : k+2=t := by dsimp [k,t];omega
  have ht : t+1=n := by dsimp [t];omega
  have hcan : a n = seq (k+2) := by rw [hk,←canonical_eq,ht]
  obtain ⟨p,hp,hd,_,he⟩ := control_exists canonical_good k
  rw [hk] at he
  have hout : a n = front seq t p := hcan.trans (by simpa only [hk] using he)
  obtain ⟨h2,h3,h5⟩ := medium_separated canonical_good rfl rfl ha hn hu
  obtain ⟨_,h7,_,hbig⟩ := medium_gate_bounds canonical_good rfl rfl hn hu
  intro hfix
  have eqF : front seq t p = n := hout.symm.trans hfix
  by_cases hh : p < 11
  · have hp' : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
    change n < front seq t 2 at h2
    change n < front seq t 3 at h3
    change front seq t 5 < n at h5
    change front seq t 7 < n at h7
    rcases hp' with rfl|rfl|rfl|rfl <;> omega
  · obtain ⟨q,hq,_,hqv⟩ := gate_power (canonical_good.positive _) hp hd
    have hpow : 2^(p-1) ≤ peak seq t := (Nat.pow_le_pow_left hq.two_le _).trans
      ((Nat.le_of_dvd (canonical_good.positive _) hqv).trans (val_le_peak (by omega : k+1 < t)))
    have he' := hbig p hp (by omega) hpow
    change front seq t p < n at he'
    omega

end A430

/- ReplayPrim -/
namespace A355269

structure State where
  oddRoot : Nat
  root : Nat
  normalFront : Nat
  normalBits : Nat
  thirdFront : Nat
  thirdBits : Nat
  deriving DecidableEq

def smallFactor (n : Nat) : Nat :=
  if n%2 = 0 then 2 else
  if n%3 = 0 then 3 else
  if n%5 = 0 then 5 else
  if n%7 = 0 then 7 else
  if n%11 = 0 then 11 else
  if n%13 = 0 then 13 else
  if Nat.gcd n 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d = 1 then n else (if Nat.gcd n 0x6ab773d4e0c91d61fb5e923003e83afd08e7abe32f0bcc2d1847a55ace27cb9c9e3c253dfabf0d401773b129199dae951a788b2474e9374afc9c9dfa724a581a76e24d1dfe21a5654e4bd477f3fc64a5804fe7d2ad != 1 then (if Nat.gcd n 0x129a58002b8ff52dc25b7cd17be3dbfa268fb63f10e89a2cc06ae0df2d5b15a80df3919d141 != 1 then (if Nat.gcd n 0x404b1388841c66fce98adf253f35b355 != 1 then (if Nat.gcd n 0xe3791ca76a32b9 != 1 then (if Nat.gcd n 0x65e88f != 1 then (if Nat.gcd n 0x143 != 1 then (if Nat.gcd n 0x11 != 1 then 17 else 19) else (if Nat.gcd n 0x17 != 1 then 23 else (if Nat.gcd n 0x1d != 1 then 29 else 31))) else (if Nat.gcd n 0xfecf != 1 then (if Nat.gcd n 0x25 != 1 then 37 else (if Nat.gcd n 0x29 != 1 then 41 else 43)) else (if Nat.gcd n 0x2f != 1 then 47 else (if Nat.gcd n 0x35 != 1 then 53 else 59)))) else (if Nat.gcd n 0x63bed507 != 1 then (if Nat.gcd n 0xff7 != 1 then (if Nat.gcd n 0x3d != 1 then 61 else 67) else (if Nat.gcd n 0x47 != 1 then 71 else (if Nat.gcd n 0x49 != 1 then 73 else 79))) else (if Nat.gcd n 0xaeefb != 1 then (if Nat.gcd n 0x53 != 1 then 83 else (if Nat.gcd n 0x59 != 1 then 89 else 97)) else (if Nat.gcd n 0x65 != 1 then 101 else (if Nat.gcd n 0x67 != 1 then 103 else 107))))) else (if Nat.gcd n 0x4f748b0ee77ed05306d1 != 1 then (if Nat.gcd n 0x689538671 != 1 then (if Nat.gcd n 0x301d != 1 then (if Nat.gcd n 0x6d != 1 then 109 else 113) else (if Nat.gcd n 0x7f != 1 then 127 else (if Nat.gcd n 0x83 != 1 then 131 else 137))) else (if Nat.gcd n 0x2fb841 != 1 then (if Nat.gcd n 0x8b != 1 then 139 else (if Nat.gcd n 0x95 != 1 then 149 else 151)) else (if Nat.gcd n 0x9d != 1 then 157 else (if Nat.gcd n 0xa3 != 1 then 163 else 167)))) else (if Nat.gcd n 0x2505159dd491 != 1 then (if Nat.gcd n 0x5586a3 != 1 then (if Nat.gcd n 0xad != 1 then 173 else (if Nat.gcd n 0xb3 != 1 then 179 else 181)) else (if Nat.gcd n 0xbf != 1 then 191 else (if Nat.gcd n 0xc1 != 1 then 193 else 197))) else (if Nat.gcd n 0x8ee05b != 1 then (if Nat.gcd n 0xc7 != 1 then 199 else (if Nat.gcd n 0xd3 != 1 then 211 else 223)) else (if Nat.gcd n 0xe3 != 1 then 227 else (if Nat.gcd n 0xe5 != 1 then 229 else 233)))))) else (if Nat.gcd n 0x1c91ec2f4c26215fd0a799722aa01ec1416e67159ed9af != 1 then (if Nat.gcd n 0x17c4fc695247616a3f4e573 != 1 then (if Nat.gcd n 0xe384dd5e23 != 1 then (if Nat.gcd n 0xe0ff != 1 then (if Nat.gcd n 0xef != 1 then 239 else 241) else (if Nat.gcd n 0xfb != 1 then 251 else (if Nat.gcd n 0x101 != 1 then 257 else 263))) else (if Nat.gcd n 0x1341eff != 1 then (if Nat.gcd n 0x10d != 1 then 269 else (if Nat.gcd n 0x10f != 1 then 271 else 277)) else (if Nat.gcd n 0x119 != 1 then 281 else (if Nat.gcd n 0x11b != 1 then 283 else 293)))) else (if Nat.gcd n 0x2da147fe0d3 != 1 then (if Nat.gcd n 0x174f5 != 1 then (if Nat.gcd n 0x133 != 1 then 307 else 311) else (if Nat.gcd n 0x139 != 1 then 313 else (if Nat.gcd n 0x13d != 1 then 317 else 331))) else (if Nat.gcd n 0x26ebcbf != 1 then (if Nat.gcd n 0x151 != 1 then 337 else (if Nat.gcd n 0x15b != 1 then 347 else 349)) else (if Nat.gcd n 0x161 != 1 then 353 else (if Nat.gcd n 0x167 != 1 then 359 else 367))))) else (if Nat.gcd n 0x91df9acab83c34b6fdbbf061 != 1 then (if Nat.gcd n 0x79ad35eaf89 != 1 then (if Nat.gcd n 0x22837 != 1 then (if Nat.gcd n 0x175 != 1 then 373 else 379) else (if Nat.gcd n 0x17f != 1 then 383 else (if Nat.gcd n 0x185 != 1 then 389 else 397))) else (if Nat.gcd n 0x418949b != 1 then (if Nat.gcd n 0x191 != 1 then 401 else (if Nat.gcd n 0x199 != 1 then 409 else 419)) else (if Nat.gcd n 0x1a5 != 1 then 421 else (if Nat.gcd n 0x1af != 1 then 431 else 433)))) else (if Nat.gcd n 0x1e42a1927fce7f != 1 then (if Nat.gcd n 0x534666d != 1 then (if Nat.gcd n 0x1b7 != 1 then 439 else (if Nat.gcd n 0x1bb != 1 then 443 else 449)) else (if Nat.gcd n 0x1c9 != 1 then 457 else (if Nat.gcd n 0x1cd != 1 then 461 else 463))) else (if Nat.gcd n 0x67e44fb != 1 then (if Nat.gcd n 0x1d3 != 1 then 467 else (if Nat.gcd n 0x1df != 1 then 479 else 487)) else (if Nat.gcd n 0x1eb != 1 then 491 else (if Nat.gcd n 0x1f3 != 1 then 499 else 503))))))) else (if Nat.gcd n 0x1ceb05e4c26f8160ef14b724fde399d50a155ade121838527e585f8e38a10c7ca7753ea21e39998a8484f3372b056c4b863096f5ef != 1 then (if Nat.gcd n 0x47fd7018f9ee2b7301cdcc659b333ddd5dd68df49a247efa10b != 1 then (if Nat.gcd n 0x11e07160deb2f40062420baf87 != 1 then (if Nat.gcd n 0x255420942871 != 1 then (if Nat.gcd n 0x40be5 != 1 then (if Nat.gcd n 0x1fd != 1 then 509 else 521) else (if Nat.gcd n 0x20b != 1 then 523 else (if Nat.gcd n 0x21d != 1 then 541 else 547))) else (if Nat.gcd n 0xaa2acff != 1 then (if Nat.gcd n 0x22d != 1 then 557 else (if Nat.gcd n 0x233 != 1 then 563 else 569)) else (if Nat.gcd n 0x23b != 1 then 571 else (if Nat.gcd n 0x241 != 1 then 577 else 587)))) else (if Nat.gcd n 0x483e9d684ad5 != 1 then (if Nat.gcd n 0x56b87 != 1 then (if Nat.gcd n 0x251 != 1 then 593 else 599) else (if Nat.gcd n 0x259 != 1 then 601 else (if Nat.gcd n 0x25f != 1 then 607 else 613))) else (if Nat.gcd n 0xe5d4485 != 1 then (if Nat.gcd n 0x269 != 1 then 617 else (if Nat.gcd n 0x26b != 1 then 619 else 631)) else (if Nat.gcd n 0x281 != 1 then 641 else (if Nat.gcd n 0x283 != 1 then 643 else 647))))) else (if Nat.gcd n 0xc8901778bf857346a67c98abb7 != 1 then (if Nat.gcd n 0x75dec461f00f != 1 then (if Nat.gcd n 0x690f7 != 1 then (if Nat.gcd n 0x28d != 1 then 653 else 659) else (if Nat.gcd n 0x295 != 1 then 661 else (if Nat.gcd n 0x2a1 != 1 then 673 else 677))) else (if Nat.gcd n 0x13b8340d != 1 then (if Nat.gcd n 0x2ab != 1 then 683 else (if Nat.gcd n 0x2b3 != 1 then 691 else 701)) else (if Nat.gcd n 0x2c5 != 1 then 709 else (if Nat.gcd n 0x2cf != 1 then 719 else 727)))) else (if Nat.gcd n 0x26a9c83b1da0183 != 1 then (if Nat.gcd n 0x17fd41e1 != 1 then (if Nat.gcd n 0x2dd != 1 then 733 else (if Nat.gcd n 0x2e3 != 1 then 739 else 743)) else (if Nat.gcd n 0x2ef != 1 then 751 else (if Nat.gcd n 0x2f5 != 1 then 757 else 761))) else (if Nat.gcd n 0x1be2655f != 1 then (if Nat.gcd n 0x301 != 1 then 769 else (if Nat.gcd n 0x305 != 1 then 773 else 787)) else (if Nat.gcd n 0x31d != 1 then 797 else (if Nat.gcd n 0x329 != 1 then 809 else 811)))))) else (if Nat.gcd n 0x27de70581d76c11a6805839ff571556d355468293cba55421bf70f14b != 1 then (if Nat.gcd n 0x805f914875686d3aa08ead1974f != 1 then (if Nat.gcd n 0x1617af25e97db != 1 then (if Nat.gcd n 0xa4f63 != 1 then (if Nat.gcd n 0x335 != 1 then 821 else 823) else (if Nat.gcd n 0x33b != 1 then 827 else (if Nat.gcd n 0x33d != 1 then 829 else 839))) else (if Nat.gcd n 0x256db61f != 1 then (if Nat.gcd n 0x355 != 1 then 853 else (if Nat.gcd n 0x359 != 1 then 857 else 859)) else (if Nat.gcd n 0x35f != 1 then 863 else (if Nat.gcd n 0x36d != 1 then 877 else 881)))) else (if Nat.gcd n 0x7aaea27de49124f != 1 then (if Nat.gcd n 0x2a578f87 != 1 then (if Nat.gcd n 0x373 != 1 then 883 else (if Nat.gcd n 0x377 != 1 then 887 else 907)) else (if Nat.gcd n 0x38f != 1 then 911 else (if Nat.gcd n 0x397 != 1 then 919 else 929))) else (if Nat.gcd n 0x31c4e00f != 1 then (if Nat.gcd n 0x3a9 != 1 then 937 else (if Nat.gcd n 0x3ad != 1 then 941 else 947)) else (if Nat.gcd n 0x3b9 != 1 then 953 else (if Nat.gcd n 0x3c7 != 1 then 967 else 971))))) else (if Nat.gcd n 0x370d4a30dc7c6a96bdf65cae84ef != 1 then (if Nat.gcd n 0x366c79245c90d != 1 then (if Nat.gcd n 0xea787 != 1 then (if Nat.gcd n 0x3d1 != 1 then 977 else 983) else (if Nat.gcd n 0x3df != 1 then 991 else (if Nat.gcd n 0x3e5 != 1 then 997 else 1009))) else (if Nat.gcd n 0x3ed19b5b != 1 then (if Nat.gcd n 0x3f5 != 1 then 1013 else (if Nat.gcd n 0x3fb != 1 then 1019 else 1021)) else (if Nat.gcd n 0x407 != 1 then 1031 else (if Nat.gcd n 0x409 != 1 then 1033 else 1039)))) else (if Nat.gcd n 0x140d45bb525c35eb != 1 then (if Nat.gcd n 0x45b8fd8f != 1 then (if Nat.gcd n 0x419 != 1 then 1049 else (if Nat.gcd n 0x41b != 1 then 1051 else 1061)) else (if Nat.gcd n 0x427 != 1 then 1063 else (if Nat.gcd n 0x42d != 1 then 1069 else 1087))) else (if Nat.gcd n 0x4df88247 != 1 then (if Nat.gcd n 0x443 != 1 then 1091 else (if Nat.gcd n 0x445 != 1 then 1093 else 1097)) else (if Nat.gcd n 0x44f != 1 then 1103 else (if Nat.gcd n 0x455 != 1 then 1109 else 1117))))))))

def strip : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _ => (0,0)
  | fuel+1, n, p, v =>
    if n % p = 0 then strip fuel (n/p) p (v+1) else (n,v)

def factorGcd : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, acc =>
    if n=1 then acc else
    let p := smallFactor n
    if p=n then 3*acc else
    let w := strip 24 (n/p) p 1
    factorGcd fuel w.1 (acc*(2*w.2+1))

def firstAvailable (normal : Bool) (d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, front, bits =>
    let z := if normal then (3*front-1)/2 else 3*front
    if bits % 2 = 0 && Nat.gcd d z == 1 then z
    else firstAvailable normal d fuel (front+1) (bits/2)

def insertFront (front bits newValue : Nat) : Nat × Nat :=
  let marked := bits ||| (1 <<< (newValue-front))
  let shift := Nat.log2 (marked ^^^ (marked+1))
  (front+shift, marked >>> shift)

def step (s : State) : Option State := do
  let d := factorGcd 24 s.root 1
  let normal := firstAvailable true d 600 s.normalFront s.normalBits
  if d=0 || normal=0 then none else
  let z ← if d%3=0 then some normal else do
    let third := firstAvailable false d 600 s.thirdFront s.thirdBits
    if third=0 then none else some (min normal third)
  let v := 2*z
  let t := Nat.sqrt v
  let square := t*t==v
  let u := if square then s.oddRoot else s.oddRoot+2
  let r := if square then t else u
  if z%3=0 then
    let b := insertFront s.thirdFront s.thirdBits (z/3)
    some ⟨u,r,s.normalFront,s.normalBits,b.1,b.2⟩
  else
    let b := insertFront s.normalFront s.normalBits (z-z/3)
    some ⟨u,r,b.1,b.2,s.thirdFront,s.thirdBits⟩

def run : Nat → State → Option State
  | 0, s => some s
  | k+1, s => match step s with
    | none => none
    | some t => run k t

end A355269

/- Weights -/
namespace A355269

def factorWeight (weight : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, acc =>
    if n=1 then acc else
    let p := smallFactor n
    if p=n then (weight+1)*acc else
    let w := strip 24 (n/p) p 1
    factorWeight weight fuel w.1 (acc*(weight*w.2+1))

theorem factorGcd_eq (k n acc : Nat) :
    factorGcd k n acc = factorWeight 2 k n acc := by
  induction k generalizing n acc with
  | zero => rfl
  | succ k ih => simp [factorGcd,factorWeight,ih]

end A355269

/- TreeBase -/
namespace A355269

inductive FactorTree
  | leaf (p : Nat)
  | pair (v : Nat) (left right : FactorTree)

def FactorTree.den : FactorTree → Nat
  | .leaf p | .pair p .. => p

def FactorTree.valid : FactorTree → Bool
  | .leaf p => decide (Nat.Prime p)
  | .pair v l r => (v == l.den*r.den) && l.valid && r.valid

def FactorTree.pick (t : FactorTree) (n : Nat) : Nat :=
  match t with
  | .leaf p => p
  | .pair _ l r => if Nat.gcd n l.den != 1 then l.pick n else r.pick n

theorem FactorTree.pick_spec (t : FactorTree) (n : Nat) (hv : t.valid = true)
    (h : ¬n.Coprime t.den) : (t.pick n).Prime ∧ t.pick n ∣ n := by
  induction t with
  | leaf p =>
    have hp : p.Prime := of_decide_eq_true hv
    exact ⟨hp, by by_contra hd; exact h (hp.coprime_iff_not_dvd.mpr hd).symm⟩
  | pair v l r il ir =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
    change ¬n.Coprime v at h
    rw [hv.1.1,Nat.coprime_mul_iff_right] at h
    simp only [pick]
    split
    next hn => exact il hv.1.2 (by simpa [Nat.coprime_iff_gcd_eq_one] using hn)
    next hn => exact ir hv.2 (fun hc => h ⟨by simpa [Nat.coprime_iff_gcd_eq_one] using hn,hc⟩)

end A355269

/- PrimeTreeData -/
namespace A355269
def trialTree : FactorTree := (.pair 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d (.pair 0x6ab773d4e0c91d61fb5e923003e83afd08e7abe32f0bcc2d1847a55ace27cb9c9e3c253dfabf0d401773b129199dae951a788b2474e9374afc9c9dfa724a581a76e24d1dfe21a5654e4bd477f3fc64a5804fe7d2ad (.pair 0x129a58002b8ff52dc25b7cd17be3dbfa268fb63f10e89a2cc06ae0df2d5b15a80df3919d141 (.pair 0x404b1388841c66fce98adf253f35b355 (.pair 0xe3791ca76a32b9 (.pair 0x65e88f (.pair 0x143 (.leaf 17) (.leaf 19)) (.pair 0x50c5 (.leaf 23) (.pair 0x383 (.leaf 29) (.leaf 31)))) (.pair 0x23b6d0437 (.pair 0xfecf (.leaf 37) (.pair 0x6e3 (.leaf 41) (.leaf 43))) (.pair 0x23e19 (.leaf 47) (.pair 0xc37 (.leaf 53) (.leaf 59))))) (.pair 0x485b2c5de43e46e77d (.pair 0x63bed507 (.pair 0xff7 (.leaf 61) (.leaf 67)) (.pair 0x63f71 (.leaf 71) (.pair 0x1687 (.leaf 73) (.leaf 79)))) (.pair 0xb9b457e25b (.pair 0xaeefb (.leaf 83) (.pair 0x21b9 (.leaf 89) (.leaf 97))) (.pair 0x10fc21 (.leaf 101) (.pair 0x2b0d (.leaf 103) (.leaf 107)))))) (.pair 0x4a127bbc30ccd7c93308e020c1950bad110ef61be3d (.pair 0x4f748b0ee77ed05306d1 (.pair 0x689538671 (.pair 0x301d (.leaf 109) (.leaf 113)) (.pair 0x22c765 (.leaf 127) (.pair 0x461b (.leaf 131) (.leaf 137)))) (.pair 0xc27df857661 (.pair 0x2fb841 (.leaf 139) (.pair 0x57e3 (.leaf 149) (.leaf 151))) (.pair 0x413621 (.leaf 157) (.pair 0x6a55 (.leaf 163) (.leaf 167))))) (.pair 0xeea7f978100656605e2b3ad (.pair 0x2505159dd491 (.pair 0x5586a3 (.leaf 173) (.pair 0x7e8f (.leaf 179) (.leaf 181))) (.pair 0x6ecf3b (.leaf 191) (.pair 0x9485 (.leaf 193) (.leaf 197)))) (.pair 0x6725b4e64b5d (.pair 0x8ee05b (.leaf 199) (.pair 0xb7cd (.leaf 211) (.leaf 223))) (.pair 0xb8d0a7 (.leaf 227) (.pair 0xd06d (.leaf 229) (.leaf 233))))))) (.pair 0x5bc8ef210534f0333af65d67e30379b977d0929719bf4754265054647877b8356bd19434d66e3575554369f0c5413a6d (.pair 0x1c91ec2f4c26215fd0a799722aa01ec1416e67159ed9af (.pair 0x17c4fc695247616a3f4e573 (.pair 0xe384dd5e23 (.pair 0xe0ff (.leaf 239) (.leaf 241)) (.pair 0x102dedd (.leaf 251) (.pair 0x10807 (.leaf 257) (.leaf 263)))) (.pair 0x1abeb5831c871 (.pair 0x1341eff (.leaf 269) (.pair 0x1253b (.leaf 271) (.leaf 277))) (.pair 0x163888f (.leaf 281) (.pair 0x143e7 (.leaf 283) (.leaf 293))))) (.pair 0x133b3c9f5f921d0507000bd5 (.pair 0x2da147fe0d3 (.pair 0x174f5 (.leaf 307) (.leaf 311)) (.pair 0x1f521a7 (.leaf 313) (.pair 0x199df (.leaf 317) (.leaf 331)))) (.pair 0x6be50caf337b7 (.pair 0x26ebcbf (.leaf 337) (.pair 0x1d90f (.leaf 347) (.leaf 349))) (.pair 0x2c5ab09 (.leaf 353) (.pair 0x202a9 (.leaf 359) (.leaf 367)))))) (.pair 0x3366efb5eeaf4a726f7f3e8d533f82c4f01179211ab55f560a3 (.pair 0x91df9acab83c34b6fdbbf061 (.pair 0x79ad35eaf89 (.pair 0x22837 (.leaf 373) (.leaf 379)) (.pair 0x386863f (.leaf 383) (.pair 0x25b41 (.leaf 389) (.leaf 397)))) (.pair 0x132e89e9376c19 (.pair 0x418949b (.leaf 401) (.pair 0x29d6b (.leaf 409) (.leaf 419))) (.pair 0x4aedb5b (.leaf 421) (.pair 0x2d8ff (.leaf 431) (.leaf 433))))) (.pair 0x5a353827d7e49aa3c7f5011bf83 (.pair 0x1e42a1927fce7f (.pair 0x534666d (.leaf 439) (.pair 0x308fb (.leaf 443) (.leaf 449))) (.pair 0x5d0651b (.leaf 457) (.pair 0x341c3 (.leaf 461) (.leaf 463)))) (.pair 0x2fb272597f54fd (.pair 0x67e44fb (.leaf 467) (.pair 0x38f39 (.leaf 479) (.leaf 487))) (.pair 0x7587c67 (.leaf 491) (.pair 0x3d475 (.leaf 499) (.leaf 503)))))))) (.pair 0x1e1b4cac263760e279761f88bfdd9093e3620e7921f6c95019ef1d0864c0937f95fbaa1c0c585c13834bae00be5b9ca3b1c9f7ff59f27528adf0eea2db2c1a9a2bfb67291385460946a0e4ca0231681ce9617ae2614ea3c72c39fcb6d0e9bc721a19bcde58ec3c89b82b2f688b81 (.pair 0x1ceb05e4c26f8160ef14b724fde399d50a155ade121838527e585f8e38a10c7ca7753ea21e39998a8484f3372b056c4b863096f5ef (.pair 0x47fd7018f9ee2b7301cdcc659b333ddd5dd68df49a247efa10b (.pair 0x11e07160deb2f40062420baf87 (.pair 0x255420942871 (.pair 0x40be5 (.leaf 509) (.leaf 521)) (.pair 0x939999d (.leaf 523) (.pair 0x483f7 (.leaf 541) (.leaf 547)))) (.pair 0x7a994883349377 (.pair 0xaa2acff (.leaf 557) (.pair 0x4e35b (.leaf 563) (.leaf 569))) (.pair 0xb870189 (.leaf 571) (.pair 0x52b0b (.leaf 577) (.leaf 587))))) (.pair 0x406eaf02d7b8127a6cc98d7b5d (.pair 0x483e9d684ad5 (.pair 0x56b87 (.leaf 593) (.leaf 599)) (.pair 0xd5445c3 (.leaf 601) (.pair 0x5ad7b (.leaf 607) (.leaf 613)))) (.pair 0xe451352ebca269 (.pair 0xe5d4485 (.leaf 617) (.pair 0x5f5bd (.leaf 619) (.leaf 631))) (.pair 0xfe50d95 (.leaf 641) (.pair 0x65915 (.leaf 643) (.leaf 647)))))) (.pair 0x66d584dbfa932d0acc7c2a9235d025e0911769c9829f80eae5d552d (.pair 0xc8901778bf857346a67c98abb7 (.pair 0x75dec461f00f (.pair 0x690f7 (.leaf 653) (.leaf 659)) (.pair 0x11f36ba9 (.leaf 661) (.pair 0x6f3c5 (.leaf 673) (.leaf 677)))) (.pair 0x1b399405df9e1d9 (.pair 0x13b8340d (.leaf 683) (.pair 0x76427 (.leaf 691) (.leaf 701))) (.pair 0x1616f5fd (.leaf 709) (.pair 0x7f9d9 (.leaf 719) (.leaf 727))))) (.pair 0x8342192519f04a2da69675c044e3b (.pair 0x26a9c83b1da0183 (.pair 0x17fd41e1 (.leaf 733) (.pair 0x860d5 (.leaf 739) (.leaf 743))) (.pair 0x19c977e3 (.leaf 751) (.pair 0x8ca4d (.leaf 757) (.leaf 761)))) (.pair 0x36518f1ed35fae9 (.pair 0x1be2655f (.leaf 769) (.pair 0x9485f (.leaf 773) (.leaf 787))) (.pair 0x1f2afcb7 (.leaf 797) (.pair 0xa02e3 (.leaf 809) (.leaf 811))))))) (.pair 0x10a85a34d72271600d2e66862f14f42697f4569d1e66463d607df4ac3c34477f3f8371b586a24bb637c95b6bd7df423f7560e566bdb07b0858f (.pair 0x27de70581d76c11a6805839ff571556d355468293cba55421bf70f14b (.pair 0x805f914875686d3aa08ead1974f (.pair 0x1617af25e97db (.pair 0xa4f63 (.leaf 821) (.leaf 823)) (.pair 0x2248eb29 (.leaf 827) (.pair 0xa9ceb (.leaf 829) (.leaf 839)))) (.pair 0x5cf8b00af78429d (.pair 0x256db61f (.leaf 853) (.pair 0xb3ba3 (.leaf 857) (.leaf 859))) (.pair 0x27be57c3 (.leaf 863) (.pair 0xbca1d (.leaf 877) (.leaf 881))))) (.pair 0x4f8184524c2c10e41143a135300745 (.pair 0x7aaea27de49124f (.pair 0x2a578f87 (.leaf 883) (.pair 0xc469d (.leaf 887) (.leaf 907))) (.pair 0x2e5bc8f9 (.leaf 911) (.pair 0xd06f7 (.leaf 919) (.leaf 929)))) (.pair 0xa5e789be0bdcc2b (.pair 0x31c4e00f (.leaf 937) (.pair 0xd98f7 (.leaf 941) (.leaf 947))) (.pair 0x3555f625 (.leaf 953) (.pair 0xe53cd (.leaf 967) (.leaf 971)))))) (.pair 0x6af598df3aaa225a0f938180585901efd95add728543ffde043042964d (.pair 0x370d4a30dc7c6a96bdf65cae84ef (.pair 0x366c79245c90d (.pair 0xea787 (.leaf 977) (.leaf 983)) (.pair 0x3b6bc7cb (.leaf 991) (.pair 0xf5995 (.leaf 997) (.leaf 1009)))) (.pair 0x102f4743ff914eeb (.pair 0x3ed19b5b (.leaf 1013) (.pair 0xfe00f (.leaf 1019) (.leaf 1021))) (.pair 0x41f4bfb1 (.leaf 1031) (.pair 0x106087 (.leaf 1033) (.leaf 1039))))) (.pair 0x1f160b4ad00a9581484379d9bf47083 (.pair 0x140d45bb525c35eb (.pair 0x45b8fd8f (.leaf 1049) (.pair 0x1103e7 (.leaf 1051) (.leaf 1061))) (.pair 0x499fcbe5 (.leaf 1063) (.pair 0x11bb13 (.leaf 1069) (.leaf 1087)))) (.pair 0x18cdf977900c91c9 (.pair 0x4df88247 (.leaf 1091) (.pair 0x124bad (.leaf 1093) (.leaf 1097))) (.pair 0x5170c36f (.leaf 1103) (.pair 0x12e6e1 (.leaf 1109) (.leaf 1117)))))))))
private theorem good_leaf {p : Nat} (h : p.Prime) : (FactorTree.leaf p).valid=true :=
  decide_eq_true h
private theorem good_pair {p : Nat} {l r : FactorTree} (hp : p=l.den*r.den)
    (hl : l.valid=true) (hr : r.valid=true) : (FactorTree.pair p l r).valid=true := by simp [FactorTree.valid,hp,hl,hr]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trialTree_valid : trialTree.valid = true :=
  (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 17) (by norm_num)) (good_leaf (p := 19) (by norm_num))) (good_pair rfl (good_leaf (p := 23) (by norm_num)) (good_pair rfl (good_leaf (p := 29) (by norm_num)) (good_leaf (p := 31) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 37) (by norm_num)) (good_pair rfl (good_leaf (p := 41) (by norm_num)) (good_leaf (p := 43) (by norm_num)))) (good_pair rfl (good_leaf (p := 47) (by norm_num)) (good_pair rfl (good_leaf (p := 53) (by norm_num)) (good_leaf (p := 59) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 61) (by norm_num)) (good_leaf (p := 67) (by norm_num))) (good_pair rfl (good_leaf (p := 71) (by norm_num)) (good_pair rfl (good_leaf (p := 73) (by norm_num)) (good_leaf (p := 79) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 83) (by norm_num)) (good_pair rfl (good_leaf (p := 89) (by norm_num)) (good_leaf (p := 97) (by norm_num)))) (good_pair rfl (good_leaf (p := 101) (by norm_num)) (good_pair rfl (good_leaf (p := 103) (by norm_num)) (good_leaf (p := 107) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 109) (by norm_num)) (good_leaf (p := 113) (by norm_num))) (good_pair rfl (good_leaf (p := 127) (by norm_num)) (good_pair rfl (good_leaf (p := 131) (by norm_num)) (good_leaf (p := 137) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 139) (by norm_num)) (good_pair rfl (good_leaf (p := 149) (by norm_num)) (good_leaf (p := 151) (by norm_num)))) (good_pair rfl (good_leaf (p := 157) (by norm_num)) (good_pair rfl (good_leaf (p := 163) (by norm_num)) (good_leaf (p := 167) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 173) (by norm_num)) (good_pair rfl (good_leaf (p := 179) (by norm_num)) (good_leaf (p := 181) (by norm_num)))) (good_pair rfl (good_leaf (p := 191) (by norm_num)) (good_pair rfl (good_leaf (p := 193) (by norm_num)) (good_leaf (p := 197) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 199) (by norm_num)) (good_pair rfl (good_leaf (p := 211) (by norm_num)) (good_leaf (p := 223) (by norm_num)))) (good_pair rfl (good_leaf (p := 227) (by norm_num)) (good_pair rfl (good_leaf (p := 229) (by norm_num)) (good_leaf (p := 233) (by norm_num)))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 239) (by norm_num)) (good_leaf (p := 241) (by norm_num))) (good_pair rfl (good_leaf (p := 251) (by norm_num)) (good_pair rfl (good_leaf (p := 257) (by norm_num)) (good_leaf (p := 263) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 269) (by norm_num)) (good_pair rfl (good_leaf (p := 271) (by norm_num)) (good_leaf (p := 277) (by norm_num)))) (good_pair rfl (good_leaf (p := 281) (by norm_num)) (good_pair rfl (good_leaf (p := 283) (by norm_num)) (good_leaf (p := 293) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 307) (by norm_num)) (good_leaf (p := 311) (by norm_num))) (good_pair rfl (good_leaf (p := 313) (by norm_num)) (good_pair rfl (good_leaf (p := 317) (by norm_num)) (good_leaf (p := 331) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 337) (by norm_num)) (good_pair rfl (good_leaf (p := 347) (by norm_num)) (good_leaf (p := 349) (by norm_num)))) (good_pair rfl (good_leaf (p := 353) (by norm_num)) (good_pair rfl (good_leaf (p := 359) (by norm_num)) (good_leaf (p := 367) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 373) (by norm_num)) (good_leaf (p := 379) (by norm_num))) (good_pair rfl (good_leaf (p := 383) (by norm_num)) (good_pair rfl (good_leaf (p := 389) (by norm_num)) (good_leaf (p := 397) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 401) (by norm_num)) (good_pair rfl (good_leaf (p := 409) (by norm_num)) (good_leaf (p := 419) (by norm_num)))) (good_pair rfl (good_leaf (p := 421) (by norm_num)) (good_pair rfl (good_leaf (p := 431) (by norm_num)) (good_leaf (p := 433) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 439) (by norm_num)) (good_pair rfl (good_leaf (p := 443) (by norm_num)) (good_leaf (p := 449) (by norm_num)))) (good_pair rfl (good_leaf (p := 457) (by norm_num)) (good_pair rfl (good_leaf (p := 461) (by norm_num)) (good_leaf (p := 463) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 467) (by norm_num)) (good_pair rfl (good_leaf (p := 479) (by norm_num)) (good_leaf (p := 487) (by norm_num)))) (good_pair rfl (good_leaf (p := 491) (by norm_num)) (good_pair rfl (good_leaf (p := 499) (by norm_num)) (good_leaf (p := 503) (by norm_num))))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 509) (by norm_num)) (good_leaf (p := 521) (by norm_num))) (good_pair rfl (good_leaf (p := 523) (by norm_num)) (good_pair rfl (good_leaf (p := 541) (by norm_num)) (good_leaf (p := 547) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 557) (by norm_num)) (good_pair rfl (good_leaf (p := 563) (by norm_num)) (good_leaf (p := 569) (by norm_num)))) (good_pair rfl (good_leaf (p := 571) (by norm_num)) (good_pair rfl (good_leaf (p := 577) (by norm_num)) (good_leaf (p := 587) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 593) (by norm_num)) (good_leaf (p := 599) (by norm_num))) (good_pair rfl (good_leaf (p := 601) (by norm_num)) (good_pair rfl (good_leaf (p := 607) (by norm_num)) (good_leaf (p := 613) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 617) (by norm_num)) (good_pair rfl (good_leaf (p := 619) (by norm_num)) (good_leaf (p := 631) (by norm_num)))) (good_pair rfl (good_leaf (p := 641) (by norm_num)) (good_pair rfl (good_leaf (p := 643) (by norm_num)) (good_leaf (p := 647) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 653) (by norm_num)) (good_leaf (p := 659) (by norm_num))) (good_pair rfl (good_leaf (p := 661) (by norm_num)) (good_pair rfl (good_leaf (p := 673) (by norm_num)) (good_leaf (p := 677) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 683) (by norm_num)) (good_pair rfl (good_leaf (p := 691) (by norm_num)) (good_leaf (p := 701) (by norm_num)))) (good_pair rfl (good_leaf (p := 709) (by norm_num)) (good_pair rfl (good_leaf (p := 719) (by norm_num)) (good_leaf (p := 727) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 733) (by norm_num)) (good_pair rfl (good_leaf (p := 739) (by norm_num)) (good_leaf (p := 743) (by norm_num)))) (good_pair rfl (good_leaf (p := 751) (by norm_num)) (good_pair rfl (good_leaf (p := 757) (by norm_num)) (good_leaf (p := 761) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 769) (by norm_num)) (good_pair rfl (good_leaf (p := 773) (by norm_num)) (good_leaf (p := 787) (by norm_num)))) (good_pair rfl (good_leaf (p := 797) (by norm_num)) (good_pair rfl (good_leaf (p := 809) (by norm_num)) (good_leaf (p := 811) (by norm_num)))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 821) (by norm_num)) (good_leaf (p := 823) (by norm_num))) (good_pair rfl (good_leaf (p := 827) (by norm_num)) (good_pair rfl (good_leaf (p := 829) (by norm_num)) (good_leaf (p := 839) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 853) (by norm_num)) (good_pair rfl (good_leaf (p := 857) (by norm_num)) (good_leaf (p := 859) (by norm_num)))) (good_pair rfl (good_leaf (p := 863) (by norm_num)) (good_pair rfl (good_leaf (p := 877) (by norm_num)) (good_leaf (p := 881) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 883) (by norm_num)) (good_pair rfl (good_leaf (p := 887) (by norm_num)) (good_leaf (p := 907) (by norm_num)))) (good_pair rfl (good_leaf (p := 911) (by norm_num)) (good_pair rfl (good_leaf (p := 919) (by norm_num)) (good_leaf (p := 929) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 937) (by norm_num)) (good_pair rfl (good_leaf (p := 941) (by norm_num)) (good_leaf (p := 947) (by norm_num)))) (good_pair rfl (good_leaf (p := 953) (by norm_num)) (good_pair rfl (good_leaf (p := 967) (by norm_num)) (good_leaf (p := 971) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 977) (by norm_num)) (good_leaf (p := 983) (by norm_num))) (good_pair rfl (good_leaf (p := 991) (by norm_num)) (good_pair rfl (good_leaf (p := 997) (by norm_num)) (good_leaf (p := 1009) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 1013) (by norm_num)) (good_pair rfl (good_leaf (p := 1019) (by norm_num)) (good_leaf (p := 1021) (by norm_num)))) (good_pair rfl (good_leaf (p := 1031) (by norm_num)) (good_pair rfl (good_leaf (p := 1033) (by norm_num)) (good_leaf (p := 1039) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 1049) (by norm_num)) (good_pair rfl (good_leaf (p := 1051) (by norm_num)) (good_leaf (p := 1061) (by norm_num)))) (good_pair rfl (good_leaf (p := 1063) (by norm_num)) (good_pair rfl (good_leaf (p := 1069) (by norm_num)) (good_leaf (p := 1087) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 1091) (by norm_num)) (good_pair rfl (good_leaf (p := 1093) (by norm_num)) (good_leaf (p := 1097) (by norm_num)))) (good_pair rfl (good_leaf (p := 1103) (by norm_num)) (good_pair rfl (good_leaf (p := 1109) (by norm_num)) (good_leaf (p := 1117) (by norm_num))))))))))
def trialDen : Nat := 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d
theorem trialTree_den : trialTree.den = trialDen := rfl
theorem smallFactor_eq (n : Nat) : smallFactor n = if n%2 = 0 then 2 else if n%3 = 0 then 3 else if n%5 = 0 then 5 else if n%7 = 0 then 7 else if n%11 = 0 then 11 else if n%13 = 0 then 13 else if Nat.gcd n trialDen = 1 then n else trialTree.pick n := by rfl

end A355269

/- PrimeCover -/
namespace A355269

private def covered (q : Nat) : Bool :=
  q ≤ 1 || q == 2 || q == 3 || q == 5 || q == 7 || q == 11 || q == 13 ||
    trialDen % q == 0 ||
    (List.range 35).any (fun k => 2 ≤ k && k < q && q%k == 0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem all_covered : (List.range 1122).all covered = true := by decide +kernel

theorem trial_covers : ∀ q ∈ Finset.range 1122,
    q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 11 → q ≠ 13 → q ∣ trialDen := by
  intro q hq hp h2 h3 h5 h7 h11 h13
  have h := List.all_eq_true.mp all_covered q (List.mem_range.mpr (Finset.mem_range.mp hq))
  by_contra hn
  have hnd : trialDen%q ≠ 0 := fun hh => hn (Nat.dvd_of_mod_eq_zero hh)
  simp [covered,show ¬q≤1 from not_le.mpr hp.one_lt,h2,h3,h5,h7,h11,h13,hnd] at h
  obtain ⟨k,_,⟨h1,hk⟩,hdiv⟩ := h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with e | e <;> omega
end A355269

/- PrimeSound -/
namespace A355269
theorem smallFactor_spec (n : Nat) (hl : 1 < n) (hb : n ≤ 1255520) :
    (smallFactor n).Prime ∧ smallFactor n ∣ n := by
  rw [smallFactor_eq]
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h2
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h3
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h5
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h7
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h11
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h13
  split
  next hg =>
    refine ⟨?_,dvd_refl n⟩
    by_contra np
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hn : q ∣ n := Nat.minFac_dvd n
    have bound := Nat.minFac_sq_le_self (by omega : 0 < n) np
    change q ^ 2 ≤ n at bound
    have qle : q < 1122 := by
      by_contra! hn
      have hsq := Nat.pow_le_pow_left hn 2
      omega
    have modq := Nat.mod_eq_zero_of_dvd hn
    have hd : q ∣ trialDen := trial_covers q (Finset.mem_range.mpr qle) hq
      (fun eq => h2 (eq ▸ modq)) (fun eq => h3 (eq ▸ modq))
      (fun eq => h5 (eq ▸ modq)) (fun eq => h7 (eq ▸ modq))
      (fun eq => h11 (eq ▸ modq)) (fun eq => h13 (eq ▸ modq))
    have hd1 := Nat.dvd_gcd hn hd
    rw [hg] at hd1
    have := Nat.dvd_one.mp hd1
    exact hq.ne_one this
  next hg =>
    apply FactorTree.pick_spec trialTree n trialTree_valid
    simpa [Nat.coprime_iff_gcd_eq_one, trialTree_den] using hg
end A355269

/- CountGeneric -/
namespace A355269

private theorem strip_sound {n p v k x w : Nat} (_hp : 1 < p)
    (he : strip k n p v = (x,w)) (hx : x ≠ 0) :
    n*p^v = x*p^w ∧ ¬p ∣ x ∧ x ≤ n := by
  induction k generalizing n v with
  | zero =>
    have bad : 0=x := congrArg Prod.fst he
    exact False.elim (hx bad.symm)
  | succ k ih =>
    simp only [strip] at he
    split at he
    next hd =>
      obtain ⟨h,hn,hx'⟩ := ih he
      have hv : n/p*p = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
      refine ⟨?_,hn,hx'.trans (Nat.div_le_self ..)⟩
      calc
        n*p^v = (n/p*p)*p^v := by rw [hv]
        _ = (n/p)*p^(v+1) := by ring
        _ = x*p^w := h
    next hd =>
      cases he
      exact ⟨rfl,fun h => hd (Nat.mod_eq_zero_of_dvd h),le_rfl⟩

private theorem factor_zero (weight k acc : Nat) : factorWeight weight k 0 acc = 0 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    have z : smallFactor 0 = 2 := rfl
    have str : strip 24 (0/2) 2 1 = (0,0) := by decide +kernel
    change factorWeight weight k (strip 24 (0/2) 2 1).1 _ = 0
    rw [str]
    exact ih _

private theorem prime_power_card {p : Nat} (hp : p.Prime) (k : Nat) :
    (p^k).divisors.card = k+1 := by
  simp [Nat.divisors_prime_pow hp]

theorem factorWeight_sound_of_primes (sf : ∀ n : Nat, 1 < n → n ≤ 1255520 → (smallFactor n).Prime ∧ smallFactor n ∣ n) (weight k n acc : Nat) (hp : 0 < n) (hb : n ≤ 1255520)
    (hok : factorWeight weight k n acc ≠ 0) :
    factorWeight weight k n acc = acc * (n^weight).divisors.card := by
  induction k generalizing n acc with
  | zero => exact False.elim (hok rfl)
  | succ k ih =>
    by_cases ho : n=1
    · subst n; simp [factorWeight]
    have hsf := sf n (by omega) hb
    let p := smallFactor n
    have hpp : p.Prime := hsf.1
    have hpn : p ∣ n := hsf.2
    by_cases eq : p = n
    · have pr : n.Prime := eq ▸ hpp
      have card := prime_power_card pr weight
      change smallFactor n = n at eq
      simp [factorWeight,ho,eq,card,Nat.mul_comm]
    generalize hs : strip 24 (n/p) p 1 = w
    obtain ⟨x,v⟩ := w
    have hstep : factorWeight weight (k+1) n acc = factorWeight weight k x (acc*(weight*v+1)) := by
      change smallFactor n ≠ n at eq
      simp only [factorWeight, ho, ↓reduceIte, eq]
      change factorWeight weight k (strip 24 (n/p) p 1).1 (acc*(weight*(strip 24 (n/p) p 1).2+1)) = _
      rw [hs]
    rw [hstep] at hok ⊢
    have hx : x ≠ 0 := by
      intro hh
      subst x
      exact hok (factor_zero weight k _)
    obtain ⟨hval,hcop,hx'⟩ := strip_sound hpp.one_lt hs hx
    have fac : n = x*p^v := by simpa [Nat.div_mul_cancel hpn] using hval
    rw [ih x _ (by omega) ((hx'.trans (Nat.div_le_self ..)).trans hb) hok]
    have cop := (hpp.coprime_iff_not_dvd.mpr hcop).symm
    have cp : (x^weight).Coprime (p^(v*weight)) := (cop.pow_left weight).pow_right _
    rw [fac, mul_pow, ← pow_mul, cp.card_divisors_mul, prime_power_card hpp]
    ring
end A355269

/- CountSound -/
namespace A355269
theorem factorWeight_sound (weight k n acc : Nat) (hp : 0 < n) (hb : n ≤ 1255520)
    (hok : factorWeight weight k n acc ≠ 0) :
    factorWeight weight k n acc = acc * (n^weight).divisors.card :=
  factorWeight_sound_of_primes smallFactor_spec weight k n acc hp hb hok
end A355269

/- Recur -/
namespace A430.Check

structure Caps where
  c2 : Nat
  c3 : Nat
  c5 : Nat
  c7 : Nat
  c11 : Nat
  c13 : Nat
  c17 : Nat
  c19 : Nat
  deriving DecidableEq

structure State where
  ix : Nat
  last : Nat
  caps : Caps
  deriving DecidableEq

def primes : List Nat := [2,3,5,7,11,13,17,19]

def cap (c : Caps) : Nat → Nat
  | 2 => c.c2 | 3 => c.c3 | 5 => c.c5 | 7 => c.c7
  | 11 => c.c11 | 13 => c.c13 | 17 => c.c17 | 19 => c.c19
  | _ => 0

def replace (c : Caps) (k : Nat) : Nat → Caps
  | 2 => {c with c2 := k} | 3 => {c with c3 := k} | 5 => {c with c5 := k}
  | 7 => {c with c7 := k} | 11 => {c with c11 := k} | 13 => {c with c13 := k}
  | 17 => {c with c17 := k} | 19 => {c with c19 := k} | _ => c

def used (c : Caps) (z : Nat) : Bool :=
  z==1 || primes.any (fun p => z%p==0 && z ≤ p*cap c p)

def seek (c : Caps) (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, k => if used c (p*k) then seek c p fuel (k+1) else p*k

def choose (c : Caps) (d : Nat) : List Nat → Option (Nat × Nat)
  | [] => some (0,0)
  | p::ps => do
    let b ← choose c d ps
    if d%p != 0 then some b else
      let z := seek c p 20 (cap c p+1)
      if z=0 then none else if b.1=0 || z ≤ b.1 then some (z,p) else some b

def special (i : Nat) : Bool := i==1 || i==2 || i==9

def step (s : State) : Option State := do
  if s.last=0 || s.last>1255520 then none else
  let d := A355269.factorWeight 1 24 s.last 1
  if d=0 || 9699690^12 % d != 0 then none else
  let (z,p) ← choose s.caps d primes
  if z=0 || (z==s.ix+1) != special (s.ix+1) then none else
    some ⟨s.ix+1,z,replace s.caps (z/p) p⟩

def run : Nat → State → Option State
  | 0, s => some s
  | k+1, s => match step s with
    | none => none
    | some t => run k t

end A430.Check

/- Front430 -/
namespace A430.Check

theorem used_iff (c : Caps) (z : Nat) : used c z=true ↔
    z=1 ∨ ∃ p∈primes, p∣z ∧ z ≤ p*cap c p := by
  simp [used,Nat.dvd_iff_mod_eq_zero]

theorem prime_ok {p : Nat} (hp : p∈primes) : p.Prime := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem prime_coverage {q d : Nat} (qp : q.Prime) (qd : q∣d) (bd : d∣9699690^12) : q∈primes := by
  have div := qp.dvd_of_dvd_pow (qd.trans bd)
  have hprod : (9699690 : Nat) = 2*3*5*7*11*13*17*19 := by decide
  rw [hprod] at div
  simp only [qp.dvd_mul] at div
  have pd {r : Nat} (rp : r.Prime) (h : q∣r) : q=r := ((Nat.dvd_prime rp).mp h).resolve_left qp.ne_one
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false]
  rcases div with (((((((v|v)|v)|v)|v)|v)|v)|v) <;> first
    | exact Or.inl (pd (by decide) v)
    | exact Or.inr (Or.inl (pd (by decide) v))
    | exact Or.inr (Or.inr (Or.inl (pd (by decide) v)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (pd (by decide) v))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pd (by decide) v)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pd (by decide) v))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pd (by decide) v)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pd (by decide) v)))))))

theorem seek_bounds (c : Caps) (p fuel k : Nat) (ok : seek c p fuel k ≠ 0) :
    ∃ i, k ≤ i ∧ seek c p fuel k=p*i ∧ used c (p*i)=false ∧ ∀ j, k ≤ j → j < i → used c (p*j)=true := by
  induction fuel generalizing k with
  | zero => exact False.elim (ok rfl)
  | succ fuel ih =>
    cases h : used c (p*k)
    · exact ⟨k,le_rfl,by simp [seek,h],h,by omega⟩
    · simp only [seek,h,↓reduceIte] at ok ⊢
      obtain ⟨i,lo,eq,un,all⟩ := ih (k+1) ok
      refine ⟨i,by omega,eq,un,fun j lj hj => ?_⟩
      by_cases e : j=k
      · simpa [e] using h
      · exact all j (by omega) hj

theorem least_multiple (c : Caps) {p : Nat} (hp : p∈primes)
    (ok : seek c p 20 (cap c p+1) ≠ 0) : IsLeast {z : Nat | 0 < z ∧ used c z=false ∧ p∣z}
      (seek c p 20 (cap c p+1)) := by
  obtain ⟨i,lo,eq,un,all⟩ := seek_bounds c p 20 (cap c p+1) ok
  have pp := (prime_ok hp).pos
  rw [eq]
  refine ⟨⟨Nat.mul_pos pp (by omega),un,dvd_mul_right ..⟩,?_⟩
  rintro w ⟨_,fresh,⟨j,rfl⟩⟩
  apply Nat.mul_le_mul_left
  by_contra! hi
  by_cases low : j ≤ cap c p
  · have u := (used_iff c (p*j)).mpr (Or.inr ⟨p,hp,dvd_mul_right ..,Nat.mul_le_mul_left p low⟩)
    simp [u] at fresh
  · have u := all j (by omega) hi
    simp [u] at fresh

theorem cap_replace (c : Caps) {p q : Nat} (hp : p∈primes) (hq : q∈primes) (k : Nat) :
    cap (replace c k p) q = if q=p then k else cap c q := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end A430.Check

/- Wide -/
namespace A430.Check

def usedF (c : Caps) (z : Nat) : Bool :=
  z==1 || ((z%2 == 0) && (z≤2*c.c2)) || ((z%3 == 0) && (z≤3*c.c3)) || ((z%5 == 0) && (z≤5*c.c5)) || ((z%7 == 0) && (z≤7*c.c7)) || ((z%11 == 0) && (z≤11*c.c11)) || ((z%13 == 0) && (z≤13*c.c13)) || ((z%17 == 0) && (z≤17*c.c17)) || ((z%19 == 0) && (z≤19*c.c19))

def seekF (c : Caps) (p : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1,k => if usedF c (p*k) then seekF c p fuel (k+1) else p*k

def covers (c : Caps) (p k : Nat) : Nat → Bool
  | 0 => true
  | n+1 => usedF c (p*(k+n+1)) && covers c p k n

def clearP (c : Caps) (d z p k : Nat) : Bool :=
  d%p != 0 || z ≤ p*(k+1) || covers c p k ((z-1)/p-k)

def clearAll (c : Caps) (d z : Nat) : Bool :=
  clearP c d z 2 c.c2 && clearP c d z 3 c.c3 && clearP c d z 5 c.c5 && clearP c d z 7 c.c7 && clearP c d z 11 c.c11 && clearP c d z 13 c.c13 && clearP c d z 17 c.c17 && clearP c d z 19 c.c19

def pivot : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | _ => 19

def stepW (s : State) (idx : Nat) : Option State := do
  if s.last=0 || s.last>1255520 then none else
  let d := A355269.factorWeight 1 24 s.last 1
  let p := pivot idx
  let z := seekF s.caps p 20 (cap s.caps p+1)
  if d=0 || 9699690^12%d != 0 || d%p != 0 || z=0 ||
      (z==s.ix+1) != special (s.ix+1) || !clearAll s.caps d z then none else
    some ⟨s.ix+1,z,replace s.caps (z/p) p⟩

def runW : Nat → Nat → State → Option State
  | 0,_,s => some s
  | k+1,pack,s => match stepW s (pack%8) with
    | none => none
    | some t => runW k (pack/8) t

end A430.Check

/- Pack -/
namespace A430.Check

def runV : Nat → Nat → State → Option State
  | 0, _, s => some s
  | k+1, pack, s =>
    let i := Nat.log2 (pack ^^^ (pack+1))
    match stepW s i with
    | none => none
    | some t => runV k (pack >>> (i+1)) t

def Reach (s t : State) : Prop :=
  ∀ (P : State → Prop), (∀ s i t, stepW s i = some t → P s → P t) → P s → P t

theorem reach_run {k code : Nat} {s t : State} (h : runV k code s=some t) :
    Reach s t := by
  induction k generalizing code s with
  | zero =>
    simp [runV] at h
    subst t
    exact fun _ _ h => h
  | succ k ih =>
    simp only [runV] at h
    split at h
    · contradiction
    rename_i x he
    exact fun P ps hs => ih h P ps (ps _ _ _ he hs)

theorem Reach.trans {s t u : State} (h : Reach s t) (h' : Reach t u) : Reach s u :=
  fun P ps hs => h' P ps (h P ps hs)

end A430.Check

/- CertSound -/
namespace A430.Check

theorem usedF_eq (c : Caps) (z : ℕ) : usedF c z = used c z := by
  simp [usedF,used,primes,cap,Bool.or_assoc]

theorem seekF_eq (c : Caps) (p k fuel : ℕ) :
    seekF c p fuel k = seek c p fuel k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ f ih => simp [seekF,seek,usedF_eq,ih]

theorem covers_sound (c : Caps) (p k n : ℕ) (h : covers c p k n=true) :
    ∀ j, k < j → j ≤ k+n → used c (p*j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [covers, Bool.and_eq_true, usedF_eq] at h
    intro j lo hi
    by_cases v : j=k+n+1
    · simpa [v] using h.1
    · exact ih h.2 j lo (by omega)

theorem clearP_sound {c : Caps} {d z p : ℕ} (hp : p∈primes)
    (h : clearP c d z p (cap c p)=true) (hd : p∣d) {w : ℕ}
    (hw : p∣w) (hlt : w < z) : used c w=true := by
  obtain ⟨k,rfl⟩ := hw
  by_cases hk : k ≤ cap c p
  · exact (used_iff ..).mpr (Or.inr ⟨p,hp,dvd_mul_right ..,Nat.mul_le_mul_left p hk⟩)
  · have lower : p * (cap c p + 1) ≤ p*k := Nat.mul_le_mul_left _ (by omega)
    have small : ¬z ≤ p*(cap c p+1) := by omega
    simp [clearP,Nat.mod_eq_zero_of_dvd hd,small] at h
    apply covers_sound c p (cap c p) _ h _ (by omega)
    have pos := (prime_ok hp).pos
    have ub : k ≤ (z-1)/p := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];omega)
    omega

theorem clearAll_sound {c : Caps} {d z p : ℕ} (hp : p∈primes)
    (h : clearAll c d z=true) : clearP c d z p (cap c p)=true := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  simp only [clearAll,Bool.and_eq_true] at h
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [cap] <;> tauto

theorem pivot_mem (i : ℕ) : pivot i∈primes := by
  cases i with | zero => decide | succ i =>
   cases i with | zero => decide | succ i =>
    cases i with | zero => decide | succ i =>
     cases i with | zero => decide | succ i =>
      cases i with | zero => decide | succ i =>
       cases i with | zero => decide | succ i =>
        cases i with | zero => decide | succ i => change 19 ∈ primes; decide

theorem used_replace {c : Caps} {d z p : ℕ} (hp : p∈primes) (hd : p∣d)
    (divz : p∣z) (fresh : used c z=false)
    (clr : clearAll c d z=true) (w : ℕ) :
    used (replace c (z/p) p) w=true ↔ used c w=true ∨ w=z := by
  have mul : p*(z/p)=z := Nat.mul_div_cancel' divz
  have lt : p*cap c p < z := by
    by_contra! hh
    have := (used_iff c z).mpr (Or.inr ⟨p,hp,divz,hh⟩)
    simp [this] at fresh
  rw [used_iff,used_iff]
  constructor
  · rintro (eq | ⟨q,hq,qw,bd⟩)
    · exact Or.inl (Or.inl eq)
    rw [cap_replace c hp hq] at bd
    by_cases h : q=p
    · subst q
      simp [mul] at bd
      by_cases eq : w=z
      · exact Or.inr eq
      · exact Or.inl ((used_iff c w).mp (clearP_sound hp (clearAll_sound hp clr) hd qw (by omega)))
    · exact Or.inl (Or.inr ⟨q,hq,qw,by simpa [h] using bd⟩)
  · rintro ((eq|⟨q,hq,qw,bd⟩)|eq)
    · exact Or.inl eq
    · refine Or.inr ⟨q,hq,qw,?_⟩
      rw [cap_replace c hp hq]
      by_cases he : q=p
      · subst q
        simp [mul]
        omega
      · simpa [he] using bd
    · subst w
      exact Or.inr ⟨p,hp,divz,by rw [cap_replace c hp hp,if_pos rfl,mul]⟩

end A430.Check

/- Matches430 -/
namespace A430.Check
open OMA.S_oeis_a356430

structure Matches (s : State) : Prop where
  large : 2 ≤ s.ix
  last : s.last=seq (s.ix-1)
  seen : ∀ z, 0 < z → (used s.caps z=true ↔ ∃ j < s.ix, seq j=z)
  fixed : ∀ j < s.ix, seq j=j+1 ↔ special (j+1)=true

theorem checked_progress {s t : State} {i : ℕ} (sm : Matches s)
    (trans : stepW s i=some t) : Matches t := by
  let d := A355269.factorWeight 1 24 s.last 1
  let p := pivot i
  let z := seekF s.caps p 20 (cap s.caps p+1)
  have support := pivot_mem i
  change p∈primes at support
  unfold stepW at trans
  split at trans <;> try contradiction
  rename_i first
  dsimp only at trans
  split at trans <;> try contradiction
  rename_i second
  change ¬(_ || _ : Bool) = true at first
  change ¬(d=0 || 9699690^12 % d != 0 || d%p != 0 || z=0 ||
      (z==s.ix+1) != special (s.ix+1) || !clearAll s.caps d z) = true at second
  simp at first second
  have hp := (prime_ok support).pos
  have hpr := prime_ok support
  have delta : d=s.last.divisors.card := by
    simpa [d] using A355269.factorWeight_sound 1 24 s.last 1 (Nat.pos_of_ne_zero first.1) first.2 second.1.1.1.1.1
  have hdd : d ∣ 9699690^12 := Nat.dvd_of_mod_eq_zero second.1.1.1.1.2
  have hpd : p∣d := Nat.dvd_of_mod_eq_zero second.1.1.1.2
  have zne : z≠0 := second.1.1.2
  have fix : (z==s.ix+1)=special (s.ix+1) := second.1.2
  have clear : clearAll s.caps d z=true := second.2
  have z_eq : z=seek s.caps p 20 (cap s.caps p+1) := seekF_eq .. 
  have zmin := least_multiple s.caps support (z_eq ▸ zne)
  rw [←z_eq] at zmin
  obtain ⟨⟨zp,zfresh,zdiv⟩,_⟩ := zmin
  have gx : 1 < Nat.gcd z d :=
    lt_of_lt_of_le hpr.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d zp) (Nat.dvd_gcd zdiv hpd))
  have fresh {v : ℕ} (vp : 0 < v) : used s.caps v=false ↔ ∀ j < s.ix, seq j≠v := by
    rw [←Bool.not_eq_true,sm.seen v vp]
    simp
  have ob := sm.large
  have l1 : s.ix-2+1=s.ix-1 := by omega
  have l2 : s.ix-2+2=s.ix := by omega
  have formula (w : ℕ) : admissible seq (s.ix-2) w ↔
      0 < w ∧ used s.caps w=false ∧ 1 < w.gcd d := by
    rw [admissible,l1,l2,←sm.last,←delta]
    exact and_congr_right (fun h => and_congr_left (fun _ => (fresh h).symm))
  have zm : IsLeast {v | admissible seq (s.ix-2) v} z := by
    refine ⟨(formula z).mpr ⟨zp,zfresh,gx⟩,?_⟩
    intro w hw
    obtain ⟨_,wf,wg⟩ := (formula w).mp hw
    by_contra! hz
    obtain ⟨q,qp,qdv⟩ := Nat.exists_prime_and_dvd (show w.gcd d ≠ 1 by omega)
    have qw : q∣w := qdv.trans (Nat.gcd_dvd_left ..)
    have qd : q∣d := qdv.trans (Nat.gcd_dvd_right ..)
    have qm := prime_coverage qp qd hdd
    have u := clearP_sound qm (clearAll_sound qm clear) qd qw hz
    simp [u] at wf
  have actual := zm.unique (canonical_good.step (s.ix-2))
  rw [l2] at actual
  change some (⟨s.ix+1,z,replace s.caps (z/p) p⟩ : State) = some t at trans
  rw [Option.some.injEq] at trans
  subst t
  refine ⟨by dsimp;omega,?_,?_,?_⟩
  · dsimp; exact actual
  · intro w wp
    dsimp only
    rw [used_replace support hpd zdiv zfresh clear,sm.seen w wp,actual]
    constructor
    · rintro (⟨j,hj,h⟩|eq)
      · exact ⟨j,by omega,h⟩
      · exact ⟨s.ix,by omega,eq.symm⟩
    · rintro ⟨j,hj,h⟩
      by_cases old : j < s.ix
      · exact Or.inl ⟨j,old,h⟩
      · have eq : j=s.ix := by omega
        exact Or.inr (eq ▸ h.symm)
  · intro j hj
    dsimp only at hj
    by_cases old : j < s.ix
    · exact sm.fixed j old
    · obtain rfl : j=s.ix := by omega
      rw [←actual,←fix,beq_iff_eq]

def startState : State := ⟨2,2,⟨1,0,0,0,0,0,0,0⟩⟩

theorem initial_match : Matches startState := by
  refine ⟨by decide,rfl,?_,?_⟩
  · intro z hz
    have base : used startState.caps z=true ↔ z=1 ∨ z=2 := by
      simp [used_iff,primes,cap,startState] <;> omega
    rw [base]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    · rintro ⟨j,hj,eq⟩
      change j<2 at hj
      interval_cases j <;> subst z <;> decide
  · intro j hj
    change j<2 at hj
    interval_cases j <;> decide
end A430.Check

/- Packed2To16384 -/
namespace A430.Check
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st2 : State := ⟨2,2,⟨1,0,0,0,0,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st514 : State := ⟨514,717,⟨358,239,85,19,0,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st1026 : State := ⟨1026,1430,⟨715,475,175,43,1,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st1538 : State := ⟨1538,2142,⟨1071,713,265,71,1,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st2050 : State := ⟨2050,2858,⟨1429,951,355,89,1,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st2562 : State := ⟨2562,3561,⟨1786,1187,443,113,11,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st3074 : State := ⟨3074,4281,⟨2142,1427,529,137,11,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st3586 : State := ⟨3586,4998,⟨2499,1665,619,161,11,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st4098 : State := ⟨4098,5709,⟨2854,1903,709,187,13,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st4610 : State := ⟨4610,6424,⟨3212,2141,797,209,13,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st5122 : State := ⟨5122,7140,⟨3570,2379,883,229,13,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st5634 : State := ⟨5634,7852,⟨3926,2617,973,253,17,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st6146 : State := ⟨6146,8566,⟨4283,2853,1061,283,17,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st6658 : State := ⟨6658,2149,⟨4640,3091,1147,307,19,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st7170 : State := ⟨7170,9994,⟨4997,3329,1237,329,19,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st7682 : State := ⟨7682,10708,⟨5354,3565,1327,353,19,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st8194 : State := ⟨8194,11420,⟨5710,3803,1421,373,23,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st8706 : State := ⟨8706,12134,⟨6067,4043,1505,401,23,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st9218 : State := ⟨9218,12848,⟨6424,4281,1591,421,23,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st9730 : State := ⟨9730,13558,⟨6779,4519,1685,443,29,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st10242 : State := ⟨10242,14271,⟨7136,4757,1771,469,29,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st10754 : State := ⟨10754,14985,⟨7494,4995,1859,493,29,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st11266 : State := ⟨11266,15702,⟨7851,5231,1949,517,31,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st11778 : State := ⟨11778,16413,⟨8206,5471,2041,539,31,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st12290 : State := ⟨12290,17126,⟨8563,5707,2131,563,31,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st12802 : State := ⟨12802,11105,⟨8920,5945,2221,583,37,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st13314 : State := ⟨13314,18554,⟨9277,6183,2309,611,37,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st13826 : State := ⟨13826,19263,⟨9633,6421,2399,637,37,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st14338 : State := ⟨14338,19980,⟨9990,6657,2491,653,41,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st14850 : State := ⟨14850,12925,⟨10344,6895,2585,679,41,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st15362 : State := ⟨15362,21402,⟨10701,7133,2675,703,41,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st15874 : State := ⟨15874,22116,⟨11058,7371,2761,727,43,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st16384 : State := ⟨16384,22827,⟨11414,7609,2849,749,43,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck514 : Reach st2 st514 := reach_run (k:=512) (code:=0x1411c41162082423098a0848c404444620938d046208882312118828c2111016208e282314045a08c14410462084829310638822c41050462088813120a20a30445c4118826442462082823109090d18828e202c4111046282) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck1026 : Reach st514 st1026 := reach_run (k:=512) (code:=0x23141011189034414608a3882310444118a022423102c88231051c2146202208b1041411990444118828e20a31021a428d8823c411620220a304471085882220a31041a09310414099208e28231302208b104441188223a04c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck1538 : Reach st1026 st1538 := reach_run (k:=512) (code:=0x41162823898462088828c4044126341050462823880b110441462042823104441a310d238508c4104846208886462088822c411c50462084424c40841162088a0c6209388231404411920d1890562088848c411c904e610888) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck2050 : Reach st1538 st2050 := reach_run (k:=512) (code:=0x4421a3120441462082828c41338824c4045046208240b10442146208e20930a2314119208c4118a0222346214c71016208881314105046208240b104724119a40450460888823141118231211c4146208222310484118842) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck2562 : Reach st2050 st2562 := reach_run (k:=512) (code:=0x118c10484620a38828c4046824c410484620888231111c44462121085882234118a0228231047105188c444246202208b10414118508e208c481104588645e208c21090462823934118822208c424104588388822c111c50462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck3074 : Reach st2562 st3074 := reach_run (k:=512) (code:=0x8231404444608a084c620888231411c411620824131051f1091880882664822e204c4111046243410464822208c412710462809208c2111046208d045188238824c4320a08cc848204c48110458813ae208c2111211880b290) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck3586 : Reach st3074 st3586 := reach_run (k:=512) (code:=0x41211882221346202b882310444118822202c441105188299c4058d0414118a0820a310444c231111c411890220931046212310444118848e231462088828c414104634045046204e240b10444118822208b104110593411c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck4098 : Reach st3586 st4098 := reach_run (k:=512) (code:=0x48471051886444098824c681314044126208e4823104441458830412620828230851c41a312044119208880b10444146208e2823084121a3105041462022093084714118821282310478823ac1104816208e44231404c822c46) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck4610 : Reach st4098 st4610 := reach_run (k:=512) (code:=0x12310468828c4044119208e280b1044411890220a3084688231045c44462025208c608242310444146208e208b10214119208208c4b02122310472411882234118a022223104121188e28e208c4411051882234058822208c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck5122 : Reach st4610 st5122 := reach_run (k:=512) (code:=0x1118a310471211b10444118908282308412058828e2189884220931041411883444116204e208b10444058824088c44110458234712118822208c444624266208280b1045c411884510518828202c411104628238824c4104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck5634 : Reach st5122 st5634 := reach_run (k:=512) (code:=0x42220a310410498820a08c411c9045880882d18222c4118822208c5047328231041051882120a3101084652c11c411882231098902208c84444118d049c4118a02482314104e05882220a3104710498d06828231411e204c48) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck6146 : Reach st5634 st6146 := reach_run (k:=512) (code:=0x2310444118824e208c50110918810908c462211231051c411882134118508208c48110518828e208c41110462223883458820848c42471051883110498820a04c41110746240b8822c4111046209910458808a08c411c4868c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck6658 : Reach st6146 st6658 := reach_run (k:=512) (code:=0x710918808822b10478823104441189035c4146208242310484118a022423104711118822204c50108458820a08cca08e208c4811049884d04118822208c50171411990412058828c4146202341262847141188220a23130822) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck7170 : Reach st6658 st7170 := reach_run (k:=512) (code:=0x10504620848231405c9046108898162220428c40441260d11c5046208882312118822c41110518823881316808a08c2860908c41110c8c904710498810a08c41d104462408888c411c4458c21110462120a08c41a0908c414) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck7682 : Reach st7170 st7682 := reach_run (k:=512) (code:=0xc411c21262042423141041a311044146208e2123104ca208c404411920824131051c411882220931046280b10445046208dc4468c411104620888231404e4116208e24231044411ac41041192048823141271823120441462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck8194 : Reach st7682 st8194 := reach_run (k:=512) (code:=0x2c44410462208848b18238908c41110462123c6a0998820a08c411710462408823241410162088d046c502714118420905623111046210a208c11171046208882312104146218910162093882314049a08c5046208c411105) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck8706 : Reach st8194 st8706 := reach_run (k:=512) (code:=0x1104588238a08c41a2204b1011111882888318824e208c50114118820908c41110262423884998820882c4119208c481a20a31051c4118822208e2810848c41110162234710462208822c41050466411104624238428c4111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck9218 : Reach st8706 st9218 := reach_run (k:=512) (code:=0x20884231411994118820908c41471046b10111118822208c211104624238828c1111046341110462808428c40971308c41090518820824c74105016208e4823120a23146208be204c41108458d04714118220908c414044624) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck9730 : Reach st9218 st9730 := reach_run (k:=512) (code:=0x1192082d04628238823120441190990502620882231411c504620888231111e208c9062209310471405882220d1890820a310424118834a71046c4045046208240d62088828c411c4126208c42462220a08c4044146208b880b) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck10242 : Reach st9730 st10242 := reach_run (k:=512) (code:=0x1710462809208c4084416208d104621238824c4105046208882312044146208e690462088828c41050458c10484620a38828c4043a126208c48462088812c4c23846458822208c4120d08c501104988238848c411104628088) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck10754 : Reach st10242 st10754 := reach_run (k:=512) (code:=0x208280b10444118908e2311620822231049882314044119088e240b08444328c41041262082823268238508c404411608a220e310444118848e208b046824231050409888220a998864710462088823120441462088823104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck11266 : Reach st10754 st11266 := reach_run (k:=512) (code:=0x2310471045881090d1882220a3101104988238a08c4111411880888d18820908c4127104622098a118823c42462088848c411c444620888231410582312044146208e240b1a0828231404904620824230845c4146202231163) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck11778 : Reach st11266 st11778 := reach_run (k:=512) (code:=0x504648231046498110518828e208c41110462820a6118820842c4628e088c4811045882234118822208c4417104988720a08c4121046210883464a08e208c4111051920c6209308214118a08e088c48110518848202c413288) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck12290 : Reach st11778 st12290 := reach_run (k:=512) (code:=0x8a08c41b4712118822112310410498822208c50470846240d10458828c4118d0441098a08e48230844411882e810a3101104988238908cc822208c4828828c4106888c414710262108822c410484620888231109c6822c410) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck12802 : Reach st12290 st12802 := reach_run (k:=512) (code:=0x18a088c11888820a310444058424e208c5012411821226098822208b101710498d0414058848208c484460a31091c411842288231a08f10458820908c412710c8b10110498820a08c411109188238828c410a418c410904628) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck13314 : Reach st12802 st13314 := reach_run (k:=512) (code:=0x3458822202c424708458808824c4104446208823462423882324104251882984118808a08c411c487462088228c4044126208c502648238822c4044468c40a101620888231409c504620824231046444d1880a208c411c484) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck13826 : Reach st13314 st13826 := reach_run (k:=512) (code:=0x4e208c481104588c444118821208c9047141193041211b1048411882234116208e2823104441189c48c444620488231049c6823140450462042423118888231411c904620828231044411890210a310ca3880b10424118a082) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck14338 : Reach st13826 st14338 := reach_run (k:=512) (code:=0x2312118822208b104710462820a08c4d08282310111118828e20c58822208c5011049883412118824e21231014413310414118821208c4868e208c90444118824f08462809208c14471046208d10518820824c21050466c82) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck14850 : Reach st14338 st14850 := reach_run (k:=512) (code:=0x31085c41461082834610902231404c508c411c4846208884d18813e208b1024411948238e04c48110458821208c6822208c50471111882226058822088c441104988238848c411104621204c51882220531051c4118d046208b1) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck15362 : Reach st14850 st15362 := reach_run (k:=512) (code:=0x44610a082310851046208e2d0462088823120c8828c4312208c4127101622088748c50410462088822c90638424c410504628231068c48110458428e208c41110462420822c4104868c414710462208824c4118a08c411104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck15874 : Reach st15362 st15874 := reach_run (k:=512) (code:=0x8828c21471046208882310919208c4105046208e690518808824c410501610844231211c4146088d1046208a208c404a4118c11c48462088414c4044116341050464823822324c08888c41478823104468231205c50462082) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck16384 : Reach st15874 st16384 := reach_run (k:=510) (code:=0x82220a310110458d0414118822e208c481118a310410918822208c4744710518820848c41110c8c4862209304471409843445046202208c90444118824e208c5011045883411118822208c48471113310444118828208c48) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem replay : Reach st2 st16384 := (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck514 ck1026) (Reach.trans ck1538 ck2050)) (Reach.trans (Reach.trans ck2562 ck3074) (Reach.trans ck3586 ck4098))) (Reach.trans (Reach.trans (Reach.trans ck4610 ck5122) (Reach.trans ck5634 ck6146)) (Reach.trans (Reach.trans ck6658 ck7170) (Reach.trans ck7682 ck8194)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck8706 ck9218) (Reach.trans ck9730 ck10242)) (Reach.trans (Reach.trans ck10754 ck11266) (Reach.trans ck11778 ck12290))) (Reach.trans (Reach.trans (Reach.trans ck12802 ck13314) (Reach.trans ck13826 ck14338)) (Reach.trans (Reach.trans ck14850 ck15362) (Reach.trans ck15874 ck16384)))))
end A430.Check

/- Fixed16 -/
namespace A430
open OMA.S_oeis_a356430 Check

theorem fixed_prefix {n : ℕ} (hn : 1 ≤ n) (hb : n≤16384) :
    a n=n ↔ n=1 ∨ n=2 ∨ n=9 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [canonical_eq]
  have final : Matches st16384 :=
    replay Matches (fun _ _ _ h hm => checked_progress hm h) initial_match
  have hi : i < st16384.ix := by change i<16384;omega
  rw [final.fixed i hi]
  simp [special,or_assoc]

end A430

/- Anchor430 -/
namespace A430
open Finset Check

private theorem anchorMatches : Matches st16384 :=
  replay Matches (fun _ _ _ h hm => checked_progress hm h) initial_match

private theorem anchor_front {p v : Nat} (hp : p ∈ primes)
    (hval : seek st16384.caps p 20 (cap st16384.caps p+1)=v)
    (hv : 0 < v) : front seq 16384 p=v := by
  have eq := least_multiple st16384.caps hp (by omega : seek st16384.caps p 20 (cap st16384.caps p+1) ≠ 0)
  rw [hval] at eq
  apply (front_spec seq 16384 (prime_ok hp).pos).unique
  have mem (w : Nat) (hw : 0 < w) :
      used st16384.caps w=true ↔ w∈seen seq 16384 := by
    rw [mem_seen_iff]; exact anchorMatches.seen w hw
  refine ⟨⟨hv,eq.1.2.2,?_⟩,?_⟩
  · intro h
    have := (mem v hv).mpr h
    simp [eq.1.2.1] at this
  · intro w hw
    exact eq.2 ⟨hw.1,Bool.eq_false_iff.mpr (fun hu => hw.2.2 ((mem w hw.1).mp hu)),hw.2.1⟩

theorem anchor_front2 : front seq 16384 2=22830 :=
  anchor_front (by decide) (by decide +kernel) (by decide)
theorem anchor_front3 : front seq 16384 3=22830 :=
  anchor_front (by decide) (by decide +kernel) (by decide)
theorem anchor_front7 : front seq 16384 7=5257 :=
  anchor_front (by decide) (by decide +kernel) (by decide)

theorem anchor_peak : peak seq 16384 < front seq 16384 2 := by
  obtain ⟨i,hi,he⟩ := peak_attained (f:=seq) (by decide : 0<16384)
  have hu := (anchorMatches.seen (seq i) (canonical_good.positive i)).mpr ⟨i,hi,rfl⟩
  rw [←he,anchor_front2]
  rcases (used_iff _ _).mp hu with h|⟨p,hp,_,hy⟩
  · omega
  · have bound : ∀ p ∈ primes, p*cap st16384.caps p<22830 := by decide +kernel
    exact hy.trans_lt (bound p hp)

theorem anchor_squares : 110 ≤ ((seen seq 16383).filter IsSquare).card := by
  let roots := (Finset.range 151).filter fun j =>
    0 < j ∧ used st16384.caps (j*j)=true ∧ j*j≠st16384.last
  have hc : 110 ≤ roots.card := by decide +kernel
  have inj : Function.Injective (fun j : Nat => j*j) := by
    intro x y e
    exact Nat.mul_self_inj.mp e
  have sub : roots.image (fun j => j*j) ⊆ (seen seq 16383).filter IsSquare := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have cond := (Finset.mem_filter.mp hj).2
    have hpos := Nat.mul_pos cond.1 cond.1
    obtain ⟨i,hi,eq⟩ := (anchorMatches.seen _ hpos).mp cond.2.1
    change i<16384 at hi
    have hl : seq 16383=st16384.last := anchorMatches.last.symm
    have hh : i≠16383 := fun e => cond.2.2 (eq.symm.trans (e ▸ hl))
    exact Finset.mem_filter.mpr ⟨mem_seen_iff.mpr ⟨i,by omega,eq⟩,⟨j,rfl⟩⟩
  have sc := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at sc
  exact hc.trans sc
end A430

/- SolveMedium430 -/
open OMA.S_oeis_a356430

theorem OMA.solution : type_of% @OMA.S_oeis_a356430.main := by
  refine ⟨A430.permutation,?_⟩
  ext n
  change (1 ≤ n ∧ a n = n) ↔ _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  by_cases hn : 1 ≤ n
  · by_cases hb : n ≤ 16384
    · simp only [hn,true_and]
      exact A430.fixed_prefix hn hb
    · by_cases hu : n ≤ 262144
      · have ha : A430.MediumAnchor A430.seq :=
          ⟨by rw [A430.anchor_front2,A430.anchor_front3], A430.anchor_peak,
            by rw [A430.anchor_front7]; decide, A430.anchor_squares⟩
        have he := A430.no_medium_fixed ha (n:=n) (by omega) hu
        omega
      · have he := A430.no_late_fixed (n := n) (by omega)
        omega
  · omega
