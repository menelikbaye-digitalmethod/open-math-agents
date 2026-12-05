import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-! Split lower-prime failures into missing first carries and missing higher copies.
For an eighteen-term window the contribution of failed higher copies has natural
density zero, by a fixed-prime digit argument and a uniform square-divisor tail.
The relative survivor comparison is localized to sparse prefixes. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R1

open Finset
open scoped Classical
open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2

/- The fixed-prime digit-block estimate adapts @kaleidoKurt's small_prime_density
in the imported ancestor. Its cutoff is arbitrary and both endpoints use their own binomial. -/
set_option maxHeartbeats 4000000 in
theorem finite_bad_rare (b : ℕ) :
    let Rare (P : ℕ → Prop) : Prop := ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L,
      C * ((range N).filter P).card ≤ N
    let finiteBad (b m : ℕ) : Prop := ∃ n ∈ ({m,m+9} : Finset ℕ), ∃ p < b, p.Prime ∧
      n.centralBinom.factorization p < (n.descFactorial 9).factorization p
    Rare (finiteBad b) := by
  intro Rare finiteBad
  have rare_iff (P : ℕ → Prop) [DecidablePred P] :
      Rare P ↔ ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter P).card ≤ N := by
    unfold Rare
    constructor <;> intro h C <;> obtain ⟨L,hL⟩ := h C <;> refine ⟨L, ?_⟩ <;> intro N hN
    · have z := hL N hN
      rw [filter_congr_decidable (range N) P (fun n => Classical.propDecidable (P n))] at z
      exact z
    · rw [filter_congr_decidable (range N) P (fun n => Classical.propDecidable (P n))]
      exact hL N hN

  let Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

  have omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
      ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
    induction j with
    | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
    | succ j ih =>
      let prev := (range (d*q^j)).filter (Omits q j)
      have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
          (prev ×ˢ range (q-1)).card := by
        apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
        · intro n hn
          obtain ⟨hr, missing⟩ := mem_filter.mp hn
          have nlt := mem_range.mp hr
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
          · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
            simpa only [pow_succ, Nat.mul_assoc] using nlt
          · intro i hi
            simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
              (missing (i+1) (by omega))
          · have h := missing 0 (by omega)
            simp only [pow_zero, Nat.div_one] at h
            have := Nat.mod_lt n (show 0 < q by omega)
            change n%q < q-1
            omega
        · intro a _ b _ eq
          have e₁ : a/q=b/q := congrArg Prod.fst eq
          have e₂ : a%q=b%q := congrArg Prod.snd eq
          rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
      rw [card_product, card_range] at bound
      exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

  have few_carries {p : ℕ} (hp : p.Prime) (T : ℕ) :
      Rare (fun n => n.centralBinom.factorization p < T) := by
    apply (rare_iff _).mpr
    intro C
    by_cases ht : T=0
    · subst T
      exact ⟨0, by simp⟩
    let q := p^T
    have hq : 2 ≤ q := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
    let j := 2*C*(q-1)+1
    have ratio : 2*C*(q-1)^j ≤ q^j := by
      have h := power_gain (q-1) (2*C*(q-1))
      rw [show q-1+1=q by omega] at h
      change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
      rw [pow_succ]
      have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) =
          (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
      rw [hh]
      dsimp [j]
      rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
      omega
    refine ⟨q^j, ?_⟩
    intro N hN
    let d := N/q^j + 1
    have pos : 0 < q^j := Nat.pow_pos (by omega)
    have lim : N < d*q^j := by
      have h := Nat.mod_lt N pos
      have e := Nat.mod_add_div N (q^j)
      dsimp [d]
      rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
      omega
    have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
        (range (d*q^j)).filter (Omits q j) := by
      intro n hn
      obtain ⟨mem, low⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
        fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
    have count := (card_le_card incl).trans (omitting_count hq j d)
    have twice := Nat.mul_le_mul_left (2*C) count
    have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
      simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
    have dd : d*q^j ≤ N+q^j := by
      dsimp [d]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
    have tot := twice.trans (scale.trans dd)
    rw [Nat.mul_assoc] at tot
    exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

  have rare_or {P Q : ℕ → Prop} (hp : Rare P) (hq : Rare Q) : Rare (fun n => P n ∨ Q n) := by
    classical
    apply (rare_iff _).mpr
    intro C
    obtain ⟨L₁,h₁⟩ := (rare_iff _).mp hp (2*C)
    obtain ⟨L₂,h₂⟩ := (rare_iff _).mp hq (2*C)
    refine ⟨max L₁ L₂, ?_⟩
    intro N hN
    apply double_bound _ (h₁ N ((le_max_left ..).trans hN)) (h₂ N ((le_max_right ..).trans hN))
    apply (card_le_card ?_).trans (card_union_le ((range N).filter P) ((range N).filter Q))
    intro n hn
    obtain ⟨hr, h | h⟩ := mem_filter.mp hn
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)

  have rare_mono {P Q : ℕ → Prop} (hq : Rare Q) (incl : ∀ n, P n → Q n) : Rare P := by
    classical
    apply (rare_iff _).mpr
    intro C
    obtain ⟨L,bound⟩ := (rare_iff _).mp hq C
    refine ⟨L,fun N h => (Nat.mul_le_mul_left C (card_le_card ?_)).trans (bound N h)⟩
    intro n hn
    obtain ⟨hr,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hr,incl n hp⟩

  have rare_initial (b : ℕ) : Rare (fun n => n < b) := by
    apply (rare_iff _).mpr
    intro C
    refine ⟨C*b,fun N hN => ?_⟩
    have incl : (range N).filter (fun n => n < b) ⊆ range b :=
      fun _ hn => mem_range.mpr (mem_filter.mp hn).2
    apply (Nat.mul_le_mul_left C (card_le_card incl)).trans
    simpa using hN

  have rare_shift {P : ℕ → Prop} (hp : Rare P) (a : ℕ) : Rare (fun n => P (n+a)) := by
    classical
    apply (rare_iff _).mpr
    intro C
    obtain ⟨L,hL⟩ := (rare_iff _).mp hp (2*C)
    refine ⟨max a L,fun N hN => ?_⟩
    have c : ((range N).filter (fun n => P (n+a))).card ≤ ((range (N+a)).filter P).card := by
      apply card_le_card_of_injOn (fun n => n+a)
      · intro n hn
        obtain ⟨hr,h⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (mem_range.mp hr) a),h⟩
      · intro x _ y _ eq
        exact Nat.add_right_cancel eq
    have hh := (Nat.mul_le_mul_left (2*C) c).trans (hL (N+a) (by omega))
    rw [Nat.mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left (hh.trans (show N+a ≤ 2*N by omega)) (by decide : 0 < 2)

  have rare_prime_failure {p : ℕ} (hp : p.Prime) :
      Rare (fun n => 18 ≤ n ∧ n.centralBinom.factorization p < (n.descFactorial 18).factorization p) := by
    apply (rare_iff _).mpr
    intro C
    let k := 72*C+1
    let q := p^k
    have hq : 72*C ≤ q := (show 72*C ≤ k by dsimp [k]; omega).trans (Nat.lt_pow_self hp.one_lt).le
    have qp : 0 < q := Nat.pow_pos hp.pos
    obtain ⟨L,hL⟩ := (rare_iff _).mp (few_carries hp (18*k)) (2*C)
    refine ⟨max L q, fun N hN => ?_⟩
    let hit (i : ℕ) := (range N).filter (fun n => 18 ≤ n ∧ q ∣ n-i)
    let large := (range 18).biUnion hit
    let low := (range N).filter (fun n => n.centralBinom.factorization p < 18*k)
    have big_count : large.card ≤ 18*(N/q+1) := by
      apply card_biUnion_le.trans
      simpa [nsmul_eq_mul] using
        sum_le_card_nsmul (range 18) (fun i => (hit i).card) (N/q+1)
          (fun i hi => multiple_count N q i (mem_range.mp hi))
    have ge : 1 ≤ N/q := (Nat.le_div_iff_mul_le qp).mpr (by simpa using (le_max_right L q).trans hN)
    have large_bound : 2*C*large.card ≤ N := calc
      2*C*large.card ≤ 2*C*(18*(N/q+1)) := Nat.mul_le_mul_left _ big_count
      _ ≤ 2*C*(18*(2*(N/q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 18 (by omega))
      _ = 72*C*(N/q) := by ring
      _ ≤ q*(N/q) := Nat.mul_le_mul_right _ hq
      _ ≤ N := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self N q
    have low_bound : 2*C*low.card ≤ N := hL N ((le_max_left ..).trans hN)
    apply double_bound _ large_bound low_bound
    apply (card_le_card ?_).trans (card_union_le large low)
    intro n hn
    obtain ⟨hr, hn18, fail⟩ := mem_filter.mp hn
    by_cases some : ∃ i < 18, q ∣ n-i
    · obtain ⟨i,hi,hit_i⟩ := some
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hr,hn18,hit_i⟩⟩)
    · have upper := valuation_window hp n k 18 hn18 (fun i hi hv => some ⟨i,hi,hv⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hr,fail.trans_le upper⟩)

  have rare_primes_below (b : ℕ) :
      Rare (fun n => ∃ p < b, p.Prime ∧ 18 ≤ n ∧
        n.centralBinom.factorization p < (n.descFactorial 18).factorization p) := by
    induction b with
    | zero => exact rare_mono (rare_initial 0) (by rintro n ⟨p,h,_⟩; omega)
    | succ b ih =>
      by_cases hp : b.Prime
      · apply rare_mono (rare_or ih (rare_prime_failure hp))
        rintro n ⟨p,h,pp,large,fail⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
        · exact Or.inl ⟨p,h',pp,large,fail⟩
        · exact Or.inr ⟨large,fail⟩
      · apply rare_mono ih
        rintro n ⟨p,h,pp,large,fail⟩
        exact ⟨p, by by_contra! hn; exact hp ((show p = b by omega) ▸ pp),pp,large,fail⟩

  have both := rare_or (rare_primes_below b) (rare_shift (rare_primes_below b) 9)
  apply rare_mono (rare_or (rare_initial 18) both)
  rintro m ⟨n,hn,p,hpb,hp,fail⟩
  by_cases hm : m < 18
  · exact Or.inl hm
  · right
    have hmn : 18 ≤ n := by
      simp only [mem_insert,mem_singleton] at hn
      rcases hn with rfl | rfl <;> omega
    have hdiv : n.descFactorial 9 ∣ n.descFactorial 18 := by
      have extend (k : ℕ) : n.descFactorial 9 ∣ n.descFactorial (9+k) := by
        induction k with
        | zero => exact dvd_rfl
        | succ k ih =>
          rw [Nat.add_succ, Nat.descFactorial_succ]
          exact ih.trans (dvd_mul_left _ _)
      exact extend 9
    have hfactor := (Nat.factorization_le_iff_dvd
      (Nat.descFactorial_pos.mpr (show 9 ≤ n by omega)).ne'
      (Nat.descFactorial_pos.mpr hmn).ne').mpr hdiv
    have hh : ∃ q < b, q.Prime ∧ 18 ≤ n ∧ n.centralBinom.factorization q <
        (n.descFactorial 18).factorization q := ⟨p,hpb,hp,hmn,lt_of_lt_of_le fail (hfactor p)⟩
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Or.inl hh
    · exact Or.inr hh

/-- The number of multiples of q² is bounded by a telescoping difference. -/
theorem square_quotient_gap (M d : ℕ) (hd : 0 < d) :
    M / (d+1)^2 + M/(d+1) ≤ M/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have h : M/(d+1)^2 * (d+1) ≤ M/(d+1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  calc
    (M/(d+1)^2 + M/(d+1))*d ≤ M/(d+1)^2*(d+1) + M/(d+1)*d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ ≤ M/(d+1) + M/(d+1)*d := Nat.add_le_add_right h _
    _ = M/(d+1)*(d+1) := by ring
    _ ≤ M := Nat.div_mul_le_self _ _

theorem square_quotient_sum (M B K : ℕ) (hB : 0 < B) :
    (∑ t ∈ range K, M/(B+t+1)^2) + M/(B+K) ≤ M/B := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_succ B k, Nat.succ_eq_add_one]
    have gap := square_quotient_gap M (B+k) (by omega)
    omega

private theorem positive_multiple_count (M q : ℕ) (hq : 0 < q) :
    ((Icc 1 M).filter (fun x => q ∣ x)).card ≤ M/q := by
  rw [← card_range (M/q)]
  apply card_le_card_of_injOn (fun x : ℕ => x/q-1)
  · intro x hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    obtain ⟨hx,hM⟩ := mem_Icc.mp hr
    have e := Nat.div_pos (Nat.le_of_dvd hx hd) hq
    have h : x/q ≤ M/q := Nat.div_le_div_right hM
    change x/q-1 ∈ range (M/q)
    exact mem_range.mpr (by omega)
  · intro x hx y hy e
    change x/q-1=y/q-1 at e
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    obtain ⟨hs,he⟩ := mem_filter.mp hy
    have h1 := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hr).1 hd) hq
    have h2 := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hs).1 he) hq
    have quot : x/q=y/q := by omega
    simpa only [Nat.div_mul_cancel hd, Nat.div_mul_cancel he] using
      congrArg (fun k : ℕ => k*q) quot

theorem large_square_count (M B : ℕ) (hB : 0 < B) :
    ((Icc 1 M).filter (fun x => ∃ q : ℕ, B < q ∧ q^2 ∣ x)).card ≤ M/B := by
  let hit (i : ℕ) := (Icc 1 M).filter (fun x => (B+i+1)^2 ∣ x)
  calc
    _ ≤ ((range M).biUnion hit).card := by
      apply card_le_card
      rintro x hx
      obtain ⟨hr,q,hq,hd⟩ := mem_filter.mp hx
      have qx : q ∣ x := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hd
      have bound := (Nat.le_of_dvd (mem_Icc.mp hr).1 qx).trans (mem_Icc.mp hr).2
      refine mem_biUnion.mpr ⟨q-B-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hr,?_⟩⟩
      simpa only [show B+(q-B-1)+1=q by omega] using hd
    _ ≤ ∑ i ∈ range M, (hit i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range M, M/(B+i+1)^2 := by
      exact sum_le_sum (fun i _ => positive_multiple_count M ((B+i+1)^2) (by positivity))
    _ ≤ _ := (Nat.le_add_right _ _).trans (square_quotient_sum M B M hB)

/-- A length-eighteen window offers eighteen translated chances for a large square. -/
theorem large_square_windows (N B : ℕ) (hB : 0 < B) :
    let largeSquare (B m : ℕ) : Prop := 9 ≤ m ∧
      ∃ i < 18, ∃ q : ℕ, B < q ∧ q^2 ∣ m-8+i
    (@Finset.filter ℕ (largeSquare B) (fun _ => Classical.propDecidable _) (range N)).card ≤ 18*((N+9)/B) := by
  intro largeSquare
  let hit (i : ℕ) := (range N).filter (fun m => 9 ≤ m ∧ ∃ q : ℕ, B < q ∧ q^2 ∣ m-8+i)
  have bound (i : ℕ) (hi : i<18) : (hit i).card ≤ (N+9)/B := by
    apply le_trans _ (large_square_count (N+9) B hB)
    apply card_le_card_of_injOn (fun m : ℕ => m-8+i)
    · intro m hm
      obtain ⟨hr,hm,hh⟩ := mem_filter.mp hm
      have := mem_range.mp hr
      change m-8+i ∈ _
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hh⟩
    · intro a ha b hb he
      have a9 := (mem_filter.mp ha).2.1
      have b9 := (mem_filter.mp hb).2.1
      change a-8+i=b-8+i at he
      omega
  calc
    _ ≤ ((range 18).biUnion hit).card := by
      apply card_le_card
      intro m hm
      obtain ⟨hr,hm,i,hi,hh⟩ := (@mem_filter ℕ (largeSquare B) (fun _ => Classical.propDecidable _) _ _).mp hm
      exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hr,hm,hh⟩⟩
    _ ≤ ∑ i ∈ range 18, (hit i).card := card_biUnion_le
    _ ≤ _ := by
      simpa [nsmul_eq_mul] using sum_le_card_nsmul (range 18) (fun i => (hit i).card)
        ((N+9)/B) (fun i hi => bound i (mem_range.mp hi))

/-- Failures where the window uses at least two copies of a prime have zero natural density. -/
theorem repeated_failures_rare :
    let Rare (P : ℕ → Prop) : Prop := ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L,
      C * ((range N).filter P).card ≤ N
    let repeatedFailure (m : ℕ) : Prop := 9 ≤ m ∧ ∃ n ∈ ({m,m+9} : Finset ℕ),
      ∃ p : ℕ, p.Prime ∧ 17 < p ∧ (∃ i < 9, p^2 ∣ n-i) ∧
        n.centralBinom.factorization p < (n.descFactorial 9).factorization p
    Rare repeatedFailure := by
  intro Rare repeatedFailure
  let finiteBad (b m : ℕ) : Prop := ∃ n ∈ ({m,m+9} : Finset ℕ), ∃ p < b, p.Prime ∧
    n.centralBinom.factorization p < (n.descFactorial 9).factorization p
  let largeSquare (B m : ℕ) : Prop := 9 ≤ m ∧
    ∃ i < 18, ∃ q : ℕ, B < q ∧ q^2 ∣ m-8+i
  intro C
  let B := 72*C+1
  have hB : 0 < B := by dsimp [B]; omega
  obtain ⟨L, hL⟩ := finite_bad_rare (B+1) (2*C)
  refine ⟨max L 9,fun N hN => ?_⟩
  have hfinite := hL N ((le_max_left L 9).trans hN)
  have hlarge : 2*C * (@Finset.filter ℕ (largeSquare B) (fun _ => Classical.propDecidable _) (range N)).card ≤ N := by
    have hcount := large_square_windows N B hB
    have hscale : 2 * (2*C * (@Finset.filter ℕ (largeSquare B) (fun _ => Classical.propDecidable _) (range N)).card) ≤ N+9 := calc
      _ ≤ 2*(2*C*(18*((N+9)/B))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
      _ = 72*C*((N+9)/B) := by ring
      _ ≤ B*((N+9)/B) := Nat.mul_le_mul_right _ (by dsimp [B]; omega)
      _ ≤ N+9 := by simpa only [Nat.mul_comm B] using Nat.div_mul_le_self (N+9) B
    have n9 : 9 ≤ N := (le_max_right L 9).trans hN
    omega
  apply double_bound _ hfinite hlarge
  apply (card_le_card ?_).trans (card_union_le (@Finset.filter ℕ (finiteBad (B+1)) (fun _ => Classical.propDecidable _) (range N)) (@Finset.filter ℕ (largeSquare B) (fun _ => Classical.propDecidable _) (range N)))
  intro m hm
  obtain ⟨hr,m9,n,hn,p,hp,_,⟨i,hi,hd⟩,fail⟩ := (@mem_filter ℕ repeatedFailure (fun _ => Classical.propDecidable _) _ _).mp hm
  by_cases cut : p ≤ B
  · exact mem_union_left _ ((@mem_filter ℕ (finiteBad (B+1)) (fun _ => Classical.propDecidable _) _ _).mpr ⟨hr,n,hn,p,by omega,hp,fail⟩)
  · apply mem_union_right
    apply (@mem_filter ℕ (largeSquare B) (fun _ => Classical.propDecidable _) _ _).mpr
    refine ⟨hr,m9,?_⟩
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with hn | hn <;> subst n
    · exact ⟨8-i,by omega,p,by omega,by simpa only [show m-8+(8-i)=m-i by omega] using hd⟩
    · exact ⟨17-i,by omega,p,by omega,by simpa only [show m-8+(17-i)=m+9-i by omega] using hd⟩

private theorem single_valuation {p n i : ℕ} (hn : 9 ≤ n) (big : 17 < p)
    (hi : i<9) (hit : p ∣ n-i) :
    (n.descFactorial 9).factorization p = (n-i).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun j hj => by
    have := mem_range.mp hj
    omega), Finsupp.finsetSum_apply]
  apply sum_eq_single i
  · intro j hj hne
    have hj := mem_range.mp hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have d := Nat.dvd_sub hd hit
      rw [show n-j-(n-i)=i-j by omega] at d
      have := Nat.le_of_dvd (by omega : 0 < i-j) d
      omega
    · have d := Nat.dvd_sub hit hd
      rw [show n-i-(n-j)=j-i by omega] at d
      have := Nat.le_of_dvd (by omega : 0 < j-i) d
      omega
  · exact fun h => (h (mem_range.mpr hi)).elim

theorem square_offset_of_valuation {p n : ℕ} (hn : 9 ≤ n) (hp : p.Prime)
    (h17 : 17 < p) (two : 2 ≤ (n.descFactorial 9).factorization p) :
    ∃ i < 9, p^2 ∣ n-i := by
  have pd : p ∣ n.descFactorial 9 := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨i,hi,hit⟩ := prime_has_offset hp pd
  rw [single_valuation hn h17 hi hit] at two
  exact ⟨i,hi,(hp.pow_dvd_iff_le_factorization (by omega)).mpr two⟩

theorem hasCarry_iff_dvd {p n : ℕ} (hp : p.Prime) :
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    hasCarry p n ↔ p ∣ n.centralBinom := by
  intro hasCarry
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne', Nat.centralBinom, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n+n)))]
  change _ ↔ 0 < _
  rw [card_pos]
  constructor
  · rintro ⟨j,hj,h⟩
    have bound := Nat.le_log_of_pow_le hp.one_lt
      (h.trans (show 2*(n%p^j) ≤ n+n by have := Nat.mod_le n (p^j); omega))
    exact ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,by omega⟩,by simpa only [two_mul] using h⟩⟩
  · rintro ⟨j,hj⟩
    obtain ⟨hr,h⟩ := mem_filter.mp hj
    exact ⟨j,(mem_Ico.mp hr).1,by simpa only [two_mul] using h⟩

/-- Appending a digit strictly below half the base preserves occurrence of a doubling carry. -/
theorem hasCarry_append {p q i : ℕ} (hi : 2*i < p) :
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    hasCarry p (p*q+i) ↔ hasCarry p q := by
  intro hasCarry
  have hp : 0<p := by omega
  have residue (k : ℕ) : (p*q+i)%p^(k+1) = p*(q%p^k)+i := by
    have modlt := Nat.mod_lt q (Nat.pow_pos (n:=k) hp)
    have upper := Nat.mul_le_mul_left p (Nat.succ_le_of_lt modlt)
    have bound : p*(q%p^k)+i < p^(k+1) := by rw [pow_succ']; nlinarith
    have e : p*q+i = p*(q%p^k)+i + p^(k+1)*(q/p^k) := by
      calc
        p*q+i = p*(q%p^k+p^k*(q/p^k))+i := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_succ']; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
  have shift (k : ℕ) : p^(k+1) ≤ 2*((p*q+i)%p^(k+1)) ↔ p^k ≤ 2*(q%p^k) := by
    rw [residue,pow_succ']
    constructor
    · intro h
      by_contra! hh
      have z := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hh)
      nlinarith
    · intro h
      have z := Nat.mul_le_mul_left p h
      nlinarith
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have h := (shift k).mp h
    refine ⟨k,?_,h⟩
    by_contra! hz
    have : k=0 := by omega
    simp only [this,pow_zero,Nat.mod_one,Nat.mul_zero] at h
    omega
  · rintro ⟨k,hk,h⟩
    exact ⟨k+1,by omega,(shift k).mpr h⟩

private theorem endpoint_lower {m n : ℕ} (hm : 9 ≤ m) (hn : n ∈ ({m,m+9} : Finset ℕ)) : 9 ≤ n := by
  simp only [mem_insert,mem_singleton] at hn
  rcases hn with hn | hn <;> omega

private theorem cofactor_carry {p n i : ℕ} (hn : 9 ≤ n) (hp : p.Prime)
    (h17 : 17 < p) (hi : i<9) (hit : p ∣ n-i) :
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    hasCarry p ((n-i)/p) ↔ p ∣ n.centralBinom := by
  intro hasCarry
  have e : p*((n-i)/p)+i=n := by rw [Nat.mul_div_cancel' hit]; omega
  have appended : hasCarry p (p*((n-i)/p)+i) ↔ hasCarry p ((n-i)/p) :=
    hasCarry_append (by omega : 2*i<p)
  rw [e] at appended
  exact appended.symm.trans (hasCarry_iff_dvd hp)

theorem passes_iff {m : ℕ} (hm : 9 ≤ m) :
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    let allCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
    let firstCopy (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → ∀ i < 9, p ∣ n-i → hasCarry p ((n-i)/p)
    let higherCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → (∃ i < 9, p^2 ∣ n-i) →
      (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
    allCopies m ↔ firstCopy m ∧ higherCopies m := by
  intro hasCarry allCopies firstCopy higherCopies
  constructor
  · intro all
    refine ⟨?_,fun n hn p hp hb hc _ => all n hn p hp hb hc⟩
    intro n hn p hp hb hc i hi hit
    have nn := endpoint_lower hm hn
    have pd : p ∣ n.descFactorial 9 := by
      rw [Nat.descFactorial_eq_prod_range]
      exact hit.trans (dvd_prod_of_mem (fun j : ℕ => n-j) (mem_range.mpr hi))
    have val := (hp.dvd_iff_one_le_factorization (Nat.descFactorial_pos.mpr nn).ne').mp pd
    apply (cofactor_carry nn hp hb hi hit).mpr
    exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mpr
      (val.trans (all n hn p hp hb hc))
  · rintro ⟨first,higher⟩ n hn p hp hb hc
    by_contra! fail
    have nn := endpoint_lower hm hn
    have pd : p ∣ n.descFactorial 9 := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨i,hi,hit⟩ := prime_has_offset hp pd
    have carry := (cofactor_carry nn hp hb hi hit).mp (first n hn p hp hb hc i hi hit)
    have one := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mp carry
    have repeated := square_offset_of_valuation nn hp hb (by omega)
    exact (not_le_of_gt fail) (higher n hn p hp hb hc repeated)

theorem fullStage_eq (N : ℕ) :
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    let aboveCube (m : ℕ) : Prop := 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)
    let allCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
    let firstCopy (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → ∀ i < 9, p ∣ n-i → hasCarry p ((n-i)/p)
    let higherCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → (∃ i < 9, p^2 ∣ n-i) →
      (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
    let screened (N : ℕ) := (range N).filter aboveCube
    let firstStage (N : ℕ) := (screened N).filter firstCopy
    let fullStage (N : ℕ) := (firstStage N).filter higherCopies
    fullStage N = (screened N).filter allCopies := by
  intro hasCarry aboveCube allCopies firstCopy higherCopies screened firstStage fullStage
  ext m
  simp only [fullStage,firstStage,mem_filter]
  constructor
  · rintro ⟨⟨mem,one⟩,high⟩
    exact ⟨mem,(passes_iff (mem_filter.mp mem).2.1).mpr ⟨one,high⟩⟩
  · rintro ⟨mem,h⟩
    obtain ⟨one,high⟩ := (passes_iff (mem_filter.mp mem).2.1).mp h
    exact ⟨⟨mem,one⟩,high⟩

theorem prefix_loss (N : ℕ) :
    let repeatedFailure (m : ℕ) : Prop := 9 ≤ m ∧ ∃ n ∈ ({m,m+9} : Finset ℕ),
      ∃ p : ℕ, p.Prime ∧ 17 < p ∧ (∃ i < 9, p^2 ∣ n-i) ∧
        n.centralBinom.factorization p < (n.descFactorial 9).factorization p
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    let aboveCube (m : ℕ) : Prop := 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)
    let firstCopy (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → ∀ i < 9, p ∣ n-i → hasCarry p ((n-i)/p)
    let higherCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → (∃ i < 9, p^2 ∣ n-i) →
      (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
    let screened (N : ℕ) := (range N).filter aboveCube
    let firstStage (N : ℕ) := (screened N).filter firstCopy
    let fullStage (N : ℕ) := (firstStage N).filter higherCopies
    (firstStage N).card ≤
        (fullStage N).card + (@Finset.filter ℕ repeatedFailure (fun _ => Classical.propDecidable _) (range N)).card := by
  intro repeatedFailure hasCarry aboveCube firstCopy higherCopies screened firstStage fullStage
  apply (card_le_card ?_).trans (card_union_le (fullStage N) (@Finset.filter ℕ repeatedFailure (fun _ => Classical.propDecidable _) (range N)))
  intro m hm
  by_cases pass : higherCopies m
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,pass⟩)
  · apply mem_union_right
    obtain ⟨hs,_⟩ := mem_filter.mp hm
    obtain ⟨hr,above⟩ := mem_filter.mp hs
    unfold higherCopies at pass
    push Not at pass
    obtain ⟨n,hn,p,hp,h17,_,hi,fail⟩ := pass
    exact (@mem_filter ℕ repeatedFailure (fun _ => Classical.propDecidable _) _ _).mpr ⟨hr,above.1,n,hn,p,hp,h17,hi,fail⟩

private theorem parent_iff :
    let aboveCube (m : ℕ) : Prop := 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)
    let allCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
    let screened (N : ℕ) := (range N).filter aboveCube
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3 ↔
        ∃ D L : ℕ, ∀ N ≥ L, (screened N).card ≤ D*((screened N).filter allCopies).card := by
  intro aboveCube allCopies screened
  classical
  have s (N : ℕ) : (range N).filter (fun m => 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ),
      ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 →
      p^2 ≤ 2*(n%p^2)) = screened N := by
    ext
    simp [screened,aboveCube]
  have f (S : Finset ℕ) : S.filter (fun m => ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n →
      (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p) =
      S.filter allCopies := by
    ext
    simp [allCopies]
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3
  simp only [s,f]

/-- Conditional retention of the first prime copy, using a carry of the single cofactor. -/
def H1 : Prop := ∃ D L : ℕ, ∀ N ≥ L,
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    let aboveCube (m : ℕ) : Prop := 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)
    let firstCopy (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → ∀ i < 9, p ∣ n-i → hasCarry p ((n-i)/p)
    let screened (N : ℕ) := (range N).filter aboveCube
    let firstStage (N : ℕ) := (screened N).filter firstCopy
    (screened N).card ≤ D*(firstStage N).card

/-- On prefixes where first-copy survivors have density at most 1/B, a fixed fraction
survives the extra multiplicity tests. Only squares within the individual factors enter. -/
def H2 : Prop := ∃ B D L : ℕ, 0 < B ∧ ∀ N ≥ L,
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    let aboveCube (m : ℕ) : Prop := 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)
    let firstCopy (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → ∀ i < 9, p ∣ n-i → hasCarry p ((n-i)/p)
    let higherCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
      p.Prime → 17 < p → p^3 ≤ 2*n → (∃ i < 9, p^2 ∣ n-i) →
      (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
    let screened (N : ℕ) := (range N).filter aboveCube
    let firstStage (N : ℕ) := (screened N).filter firstCopy
    let fullStage (N : ℕ) := (firstStage N).filter higherCopies
    B*(firstStage N).card ≤ N →
      (firstStage N).card ≤ D*(fullStage N).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3 := by
  let repeatedFailure (m : ℕ) : Prop := 9 ≤ m ∧ ∃ n ∈ ({m,m+9} : Finset ℕ),
    ∃ p : ℕ, p.Prime ∧ 17 < p ∧ (∃ i < 9, p^2 ∣ n-i) ∧
      n.centralBinom.factorization p < (n.descFactorial 9).factorization p
  let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
  let aboveCube (m : ℕ) : Prop := 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)
  let allCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
  let firstCopy (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → ∀ i < 9, p ∣ n-i → hasCarry p ((n-i)/p)
  let higherCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → (∃ i < 9, p^2 ∣ n-i) →
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
  let screened (N : ℕ) := (range N).filter aboveCube
  let firstStage (N : ℕ) := (screened N).filter firstCopy
  let fullStage (N : ℕ) := (firstStage N).filter higherCopies
  intro ⟨A,L1,h1⟩ ⟨B,D,L2,hB,h2⟩
  obtain ⟨L3,h3⟩ := repeated_failures_rare (2*B)
  apply parent_iff.mpr
  refine ⟨A*(max D 2),max L1 (max L2 L3),?_⟩
  intro N hN
  have l1 : L1 ≤ N := (le_max_left ..).trans hN
  have l2 : L2 ≤ N := (le_max_left ..).trans ((le_max_right ..).trans hN)
  have l3 : L3 ≤ N := (le_max_right ..).trans ((le_max_right ..).trans hN)
  change (screened N).card ≤ _*((screened N).filter allCopies).card
  have stage : fullStage N = (screened N).filter allCopies := fullStage_eq N
  rw [← stage]
  have retention : (firstStage N).card ≤ (max D 2)*(fullStage N).card := by
    by_cases sparse : B*(firstStage N).card ≤ N
    · exact (h2 N l2 sparse).trans (Nat.mul_le_mul_right _ (le_max_left ..))
    · have small : B*(2*(@Finset.filter ℕ repeatedFailure (fun _ => Classical.propDecidable _) (range N)).card) < B*(firstStage N).card := calc
        _ = (2*B)*(@Finset.filter ℕ repeatedFailure (fun _ => Classical.propDecidable _) (range N)).card := by ring
        _ ≤ N := h3 N l3
        _ < _ := lt_of_not_ge sparse
      have few := Nat.lt_of_mul_lt_mul_left small
      have loss : (firstStage N).card ≤ (fullStage N).card + (@Finset.filter ℕ repeatedFailure (fun _ => Classical.propDecidable _) (range N)).card :=
        prefix_loss N
      have half : (firstStage N).card ≤ 2*(fullStage N).card := by omega
      exact half.trans (Nat.mul_le_mul_right _ (le_max_right ..))
  exact (h1 N l1).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left A retention)

/-- The two localized statements are individually necessary, as well as jointly sufficient. -/
theorem branches_of_parent (h : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3) : H1 ∧ H2 := by
  let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
  let aboveCube (m : ℕ) : Prop := 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)
  let allCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
  let firstCopy (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → ∀ i < 9, p ∣ n-i → hasCarry p ((n-i)/p)
  let higherCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → (∃ i < 9, p^2 ∣ n-i) →
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
  let screened (N : ℕ) := (range N).filter aboveCube
  let firstStage (N : ℕ) := (screened N).filter firstCopy
  let fullStage (N : ℕ) := (firstStage N).filter higherCopies
  obtain ⟨D,L,h⟩ := parent_iff.mp h
  have global (N : ℕ) (hN : L ≤ N) : (screened N).card ≤ D*(fullStage N).card := by
    have stage : fullStage N = (screened N).filter allCopies := fullStage_eq N
    rw [stage]
    exact h N hN
  refine ⟨⟨D,L,fun N hN => (global N hN).trans
    (Nat.mul_le_mul_left _ (card_filter_le (firstStage N) higherCopies))⟩,1,D,L,by decide,?_⟩
  change ∀ N ≥ L, 1*(firstStage N).card ≤ N → (firstStage N).card ≤ D*(fullStage N).card
  intro N hN _
  exact (card_filter_le (screened N) firstCopy).trans (global N hN)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R1
