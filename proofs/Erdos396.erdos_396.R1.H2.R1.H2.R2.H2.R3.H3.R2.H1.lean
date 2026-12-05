import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R2
import Mathlib

/-! Bound the loss when a paired-window test omits small primes and extra copies. -/

open Finset
open scoped Classical
open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2

-- The repeated-copy estimate is adapted from the R1.H3.R1 sibling.
-- The digit-box and shell counts are adapted from @yuka30240's R3.H3.R2 reduction.

/- The fixed-prime digit-block estimate adapts @kaleidoKurt's small_prime_density
in the imported ancestor. Its cutoff is arbitrary and both endpoints use their own binomial. -/
set_option maxHeartbeats 4000000 in
private theorem finite_bad_rare (b : ℕ) :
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
private theorem square_quotient_gap (M d : ℕ) (hd : 0 < d) :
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

private theorem square_quotient_sum (M B K : ℕ) (hB : 0 < B) :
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

private theorem large_square_count (M B : ℕ) (hB : 0 < B) :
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
private theorem large_square_windows (N B : ℕ) (hB : 0 < B) :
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
private theorem repeated_failures_rare :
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

private theorem square_offset_of_valuation {p n : ℕ} (hn : 9 ≤ n) (hp : p.Prime)
    (h17 : 17 < p) (two : 2 ≤ (n.descFactorial 9).factorization p) :
    ∃ i < 9, p^2 ∣ n-i := by
  have pd : p ∣ n.descFactorial 9 := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨i,hi,hit⟩ := prime_has_offset hp pd
  rw [single_valuation hn h17 hi hit] at two
  exact ⟨i,hi,(hp.pow_dvd_iff_le_factorization (by omega)).mpr two⟩

private theorem hasCarry_iff_dvd {p n : ℕ} (hp : p.Prime) :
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


/-- There are at most b choices for each of the d low digits. The prefix has
A choices. Division and remainder recover the number at every induction step. -/
private lemma count_digit_box (p b A d : ℕ) (hp : 0 < p) :
    ((range (A * p ^ d)).filter fun q => ∀ j < d, q / p ^ j % p < b).card ≤
      A * b ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let tails := (range (A * p ^ d)).filter fun q => ∀ j < d, q / p ^ j % p < b
    calc
      _ ≤ (tails ×ˢ range b).card := by
        apply card_le_card_of_injOn (fun q => (q / p, q % p))
        · intro q hq
          obtain ⟨hq, hd⟩ := mem_filter.mp hq
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
          · apply (Nat.div_lt_iff_lt_mul hp).mpr
            simpa [pow_succ, mul_assoc] using mem_range.mp hq
          · intro j hj
            simpa [Nat.div_div_eq_div_mul, pow_succ'] using hd (j + 1) (by omega)
          · exact mem_range.mpr (by simpa using hd 0 (by omega))
        · intro a _ b _ h
          have hq := congrArg Prod.fst h
          have hr := congrArg Prod.snd h
          dsimp at hq hr
          calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
               _ = b := by rw [hq, hr, Nat.div_add_mod]
      _ ≤ _ := by
        rw [card_product, card_range, pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul_right _ ih

/-- Count low-digit cofactors q ≤ Y by completing the final block of length p^d. -/
private lemma count_low_cofactors (p Y d : ℕ) (hp : 2 ≤ p) (hY : p ^ d ≤ Y) :
    (((range (Y + 1)).filter fun q => ∀ j < d, 2 * (q / p ^ j % p) < p).card : ℝ) ≤
      2 * Y * (2 / 3 : ℝ) ^ d := by
  let A := Y / p ^ d + 1
  let b := (p + 1) / 2
  have hpos : 0 < p ^ d := pow_pos (by omega) _
  have cover : (range (Y + 1)).filter (fun q => ∀ j < d, 2 * (q / p ^ j % p) < p) ⊆
      (range (A * p ^ d)).filter (fun q => ∀ j < d, q / p ^ j % p < b) := by
    intro q hq
    obtain ⟨hq, hd⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_range.mpr ?_, fun j hj => ?_⟩
    · have hq' := mem_range.mp hq
      have h := Nat.lt_mul_div_succ Y hpos
      rw [mul_comm] at h
      exact (by omega : q ≤ Y) |>.trans_lt h
    · have h := hd j hj
      dsimp [b]
      omega
  have hcount := (card_le_card cover).trans (count_digit_box p b A d (by omega))
  have ha : A * p ^ d ≤ 2 * Y := by
    dsimp [A]
    have h := Nat.div_mul_le_self Y (p ^ d)
    rw [Nat.add_mul, one_mul]
    omega
  have hb : 3 * b ≤ 2 * p := by dsimp [b]; omega
  have hb' : (b : ℝ) ≤ (p : ℝ) * (2 / 3 : ℝ) := by
    have hr : 3 * (b : ℝ) ≤ 2 * p := by exact_mod_cast hb
    linarith
  have ha' : (A : ℝ) * (p : ℝ) ^ d ≤ 2 * Y := by exact_mod_cast ha
  calc
    _ ≤ (A : ℝ) * (b : ℝ) ^ d := by exact_mod_cast hcount
    _ ≤ (A : ℝ) * ((p : ℝ) * (2/3 : ℝ)) ^ d := by gcongr
    _ = ((A : ℝ) * (p : ℝ) ^ d) * (2/3 : ℝ) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by gcongr

/-- Every prime above the e-th root of X consumes one of fewer than e
distinct prime factors of a positive integer m ≤ X. -/
private lemma large_prime_divisor_count {X m e : ℕ} (he : 0 < e) (hm : 0 < m) (hmX : m ≤ X)
    (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) (hlarge : ∀ p ∈ s, X < p ^ e) :
    s.card < e := by
  by_contra! h
  have hs : s.Nonempty := card_pos.mp (by omega)
  let p := s.min' hs
  have hpm : p ∈ s := s.min'_mem hs
  have hdvd := (prod_dvd_prod_of_subset _ _ id hsub).trans m.prod_primeFactors_dvd
  have hprod : p ^ s.card ≤ ∏ q ∈ s, q := by
    simpa using (prod_le_prod' (s := s) (f := fun _ => p) (g := id)
      (fun q hq => s.min'_le q hq))
  have hpow : p ^ e ≤ p ^ s.card := Nat.pow_le_pow_right
    (Nat.prime_of_mem_primeFactors (hsub hpm)).pos h
  exact (not_lt_of_ge (hpow.trans (hprod.trans ((Nat.le_of_dvd hm hdvd).trans hmX))))
    (hlarge p hpm)

/-- Sum the number of large prime divisors over m in [1,X] to bound the total
number of multiples in a shell. -/
private lemma shell_multiples (X j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ X < p ^ (j + 2)) :
    ∑ p ∈ s, X / p ≤ X * (j + 1) := by
  classical
  have count (a : ℕ) (ha : a < X) : (s.filter (fun p => p ∣ a + 1)).card ≤ j + 1 := by
    apply Nat.le_of_lt_succ
    apply large_prime_divisor_count (X := X) (m := a + 1) (by omega) (by omega) ha
    · intro p hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, hd, by omega⟩
    · intro p hp
      exact (hs p (mem_filter.mp hp).1).2
  calc
    _ = ∑ a ∈ range X, (s.filter (fun p => p ∣ a + 1)).card := by
      simp_rw [← Nat.card_multiples X, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _a ∈ range X, (j + 1) := sum_le_sum fun a ha => count a (mem_range.mp ha)
    _ = _ := by simp


private theorem high_digit_dvd {n p j : ℕ} (hp : p.Prime)
    (h : p ≤ 2 * (n / p ^ j % p)) : p ∣ n.centralBinom := by
  have hres : n % p ^ (j + 1) = (n / p ^ j % p) * p ^ j + n % p ^ j := by
    rw [pow_succ, Nat.mod_mul]
    ring
  apply hasCarry_iff_dvd hp |>.mp
  refine ⟨j + 1, by omega, ?_⟩
  rw [hres, pow_succ]
  calc
    p ^ j * p ≤ p ^ j * (2 * (n / p ^ j % p)) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by ring_nf; omega

private theorem cofactor_low {n p i r : ℕ} (hp : p.Prime)
    (hi : i < p) (hin : i ≤ n) (hd : p ∣ n - i) (hmiss : ¬ p ∣ n.centralBinom) :
    2 * (((n - i) / p / p ^ r) % p) < p := by
  have he : (n - i) / p * p + i = n := by
    rw [Nat.div_mul_cancel hd, Nat.sub_add_cancel hin]
  have hq : n / p = (n - i) / p := by
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
  apply Nat.lt_of_not_ge
  intro h
  apply hmiss
  apply high_digit_dvd (j := r + 1) hp
  simpa only [pow_succ', ← Nat.div_div_eq_div_mul, hq] using h

private def Cofactors (X j p : ℕ) : Finset ℕ :=
  (range (X / p + 1)).filter fun q => ∀ r < j, 2 * (q / p ^ r % p) < p

private def ShellPrimes (X j : ℕ) : Finset ℕ :=
  (range (X + 1)).filter fun p => p.Prime ∧ p ^ (j + 1) ≤ X ∧ X < p ^ (j + 2)

private def Shell (X j i : ℕ) : Finset ℕ :=
  (ShellPrimes X j).biUnion fun p => (Cofactors X j p).image fun q => p * q + i

private theorem shell_card (X j i : ℕ) :
    ((Shell X j i).card : ℝ) ≤ (2 * ((j : ℝ) + 1) * (2/3 : ℝ) ^ j) * X := by
  have bound (p : ℕ) (h : p ∈ ShellPrimes X j) :
      (((Cofactors X j p).image fun q => p * q + i).card : ℝ) ≤
        2 * (X / p : ℕ) * (2/3 : ℝ) ^ j := by
    have hp := (mem_filter.mp h).2
    have hY : p ^ j ≤ X / p :=
      (Nat.le_div_iff_mul_le hp.1.pos).mpr (by simpa [pow_succ] using hp.2.1)
    exact (by exact_mod_cast (card_image_le :
        ((Cofactors X j p).image fun q => p * q + i).card ≤ (Cofactors X j p).card)
      : _ ≤ ((Cofactors X j p).card : ℝ)).trans
      (count_low_cofactors p _ j hp.1.two_le hY)
  have hmass := shell_multiples X j (ShellPrimes X j) fun p h =>
    ⟨(mem_filter.mp h).2.1, (mem_filter.mp h).2.2.2⟩
  have hmass' : (∑ p ∈ ShellPrimes X j, (↑(X / p) : ℝ)) ≤ (X : ℝ) * (j + 1) := by
    exact_mod_cast hmass
  change (((ShellPrimes X j).biUnion fun p =>
    (Cofactors X j p).image fun q => p * q + i).card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ ShellPrimes X j, (((Cofactors X j p).image
        fun q => p * q + i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ ShellPrimes X j, 2 * (X / p : ℕ) * (2/3 : ℝ) ^ j := sum_le_sum bound
    _ = 2 * (∑ p ∈ ShellPrimes X j, (↑(X / p) : ℝ)) * (2/3 : ℝ) ^ j := by
      rw [mul_sum, sum_mul]
    _ ≤ 2 * ((X : ℝ) * (j + 1)) * (2/3 : ℝ) ^ j := by gcongr
    _ = _ := by ring

private theorem shell_weight (j : ℕ) :
    2 * ((j : ℝ) + 1) * (2/3 : ℝ) ^ j ≤ 10 * (5/6 : ℝ) ^ j := by
  have h : (j : ℝ) + 5 ≤ 5 * (5/4 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      push_cast
      rw [pow_succ]
      have hm := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 5/4)
      linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ 2 * (5 * (5/4 : ℝ) ^ j) * (2/3 : ℝ) ^ j := by gcongr; linarith
    _ = 10 * (5/6 : ℝ) ^ j := by
      rw [show (5/6 : ℝ) = 5/4 * (2/3) by norm_num, mul_pow]
      ring

private theorem sum_shells (J : Finset ℕ) (d : ℕ) (hJ : ∀ j ∈ J, d ≤ j) :
    ∑ j ∈ J, (5/6 : ℝ) ^ j ≤ 6 * (5/6 : ℝ) ^ d := by
  have hinj : Set.InjOn (fun j : ℕ => j - d) J := by
    intro a ha b hb hab
    have := hJ a ha
    have := hJ b hb
    dsimp at hab
    omega
  have hs : Summable (fun j : ℕ => (5/6 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : (∑ j ∈ J.image (fun j => j - d), (5/6 : ℝ) ^ j) ≤ 6 := by
    have h := hs.sum_le_tsum (J.image (fun j => j - d)) fun _ _ => by positivity
    rwa [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5/6)
      (by norm_num : (5/6 : ℝ) < 1), show (1 - (5/6 : ℝ))⁻¹ = 6 by norm_num] at h
  calc
    _ = ∑ j ∈ J, (5/6 : ℝ) ^ d * (5/6 : ℝ) ^ (j - d) := by
      apply sum_congr rfl
      intro j hj
      rw [← pow_add, Nat.add_sub_of_le (hJ j hj)]
    _ = (5/6 : ℝ) ^ d * ∑ j ∈ J.image (fun j => j - d), (5/6 : ℝ) ^ j := by
      rw [mul_sum, sum_image hinj]
    _ ≤ _ := by
      rw [mul_comm (6 : ℝ)]
      gcongr

private def LowFailure (X d i n : ℕ) : Prop :=
  9 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ^ d ≤ X ∧ p ∣ n - i ∧ ¬ p ∣ n.centralBinom

private theorem low_failure_count (X d i : ℕ) (hd : 0 < d) (hi : i < 9) :
    (((range (X + 1)).filter (LowFailure X d i)).card : ℝ) ≤
      60 * (5/6 : ℝ) ^ (d - 1) * X := by
  let J := (range (X + 1)).filter (d - 1 ≤ ·)
  have cover : (range (X + 1)).filter (LowFailure X d i) ⊆
      J.biUnion fun j => Shell X j i := by
    intro n hn
    obtain ⟨hn, hn9, p, hp, hp17, hpow, hdiv, hmiss⟩ := mem_filter.mp hn
    have hnX : n ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hpX : p ≤ X := (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
    have hlog := Nat.le_log_of_pow_le hp.one_lt hpow
    let j := Nat.log p X - 1
    have hj : j + 1 = Nat.log p X := by dsimp [j]; omega
    have hjX := Nat.log_le_self p X
    have hjJ : j ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    have hps : p ∈ ShellPrimes X j := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), hp, ?_, ?_⟩
      · rw [hj]; exact Nat.pow_log_le_self _ (by omega)
      · simpa only [show j + 2 = (Nat.log p X).succ by omega] using
          Nat.lt_pow_succ_log_self hp.one_lt X
    refine mem_biUnion.mpr ⟨j, hjJ, mem_biUnion.mpr ⟨p, hps, mem_image.mpr ?_⟩⟩
    refine ⟨(n - i) / p, mem_filter.mpr ⟨mem_range.mpr ?_, fun r _ => ?_⟩, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n - i ≤ X))
    · exact cofactor_low hp (by omega) (by omega) hdiv hmiss
    · rw [Nat.mul_div_cancel' hdiv, Nat.sub_add_cancel (by omega : i ≤ n)]
  have hsum := sum_shells J (d - 1) (fun j hj => (mem_filter.mp hj).2)
  calc
    _ ≤ ((J.biUnion fun j => Shell X j i).card : ℝ) := by exact_mod_cast card_le_card cover
    _ ≤ ∑ j ∈ J, ((Shell X j i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ j ∈ J, 10 * (5/6 : ℝ) ^ j * X := by
      exact sum_le_sum fun j _ => (shell_card X j i).trans
        (mul_le_mul_of_nonneg_right (shell_weight j) (by positivity))
    _ = 10 * (∑ j ∈ J, (5/6 : ℝ) ^ j) * X := by rw [mul_sum, sum_mul]
    _ ≤ _ := by
      calc
        _ ≤ 10 * (6 * (5/6 : ℝ) ^ (d - 1)) * X := by gcongr
        _ = _ := by ring

private def SmallFailure (N d m : ℕ) : Prop :=
  ∃ n ∈ ({m, m + 9} : Finset ℕ), ∃ i < 9, LowFailure (N + 9) d i n

private theorem small_failure_budget (N h d : ℕ) (hN : 9 ≤ N) (hd : 4*h+58 ≤ d) :
    2^(h+1) * ((range N).filter (SmallFailure N d)).card ≤ N := by
  let X := N + 9
  let B := (range N).filter (SmallFailure N d)
  let E := (range 9).biUnion fun i => (range (X+1)).filter (LowFailure X d i)
  have cover : B ⊆ E ∪ (E.image fun n => n - 9) := by
    intro m hm
    obtain ⟨hm, n, hn, i, hi, hfail⟩ := mem_filter.mp hm
    have hmN := mem_range.mp hm
    have h_n : n = m ∨ n = m + 9 := by simpa only [mem_insert, mem_singleton] using hn
    have hnE : n ∈ E := mem_biUnion.mpr ⟨i, mem_range.mpr hi,
      mem_filter.mpr ⟨mem_range.mpr (by dsimp [X]; omega), hfail⟩⟩
    rcases h_n with rfl | rfl
    · exact mem_union_left _ hnE
    · exact mem_union_right _ (mem_image.mpr ⟨m+9, hnE, by omega⟩)
  have size : B.card ≤ 2 * E.card := by
    have h := (card_le_card cover).trans (card_union_le E _)
    have h' : (E.image fun n => n - 9).card ≤ E.card := card_image_le
    omega
  have e_size : (E.card : ℝ) ≤ 9 * (60 * (5/6 : ℝ) ^ (d-1) * X) := by
    change (((range 9).biUnion fun i =>
      (range (X+1)).filter (LowFailure X d i)).card : ℝ) ≤ _
    calc
      _ ≤ ∑ i ∈ range 9, (((range (X+1)).filter (LowFailure X d i)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ range 9, 60 * (5/6 : ℝ) ^ (d-1) * X :=
        sum_le_sum fun i hi => low_failure_count X d i (by omega) (mem_range.mp hi)
      _ = _ := by simp
  have hx : (X : ℝ) ≤ 2 * N := by
    have hx : X ≤ 2 * N := by dsimp [X]; omega
    exact_mod_cast hx
  have hb : (B.card : ℝ) ≤ (2160 * (5/6 : ℝ) ^ (d-1)) * N := by
    calc
      _ ≤ 2 * (E.card : ℝ) := by exact_mod_cast size
      _ ≤ 2 * (9 * (60 * (5/6 : ℝ) ^ (d-1) * X)) := by gcongr
      _ ≤ 2 * (9 * (60 * (5/6 : ℝ) ^ (d-1) * (2 * N))) := by gcongr
      _ = _ := by ring
  have hr : (5/6 : ℝ) ^ (d-1) ≤ (5/6 : ℝ) ^ (4*h+57) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc : (2 : ℝ)^(h+1) * (2160 * (5/6 : ℝ) ^ (d-1)) ≤ 1 := by
    calc
      _ ≤ (2 : ℝ)^(h+1) * (2160 * (5/6 : ℝ) ^ (4*h+57)) := by gcongr
      _ = (4320 * (5/6 : ℝ)^57) * (2 * (5/6 : ℝ)^4)^h := by
        rw [pow_succ (2 : ℝ), pow_add, pow_mul, mul_pow]
        ring
      _ ≤ 1 * 1^h := by
        gcongr <;> norm_num
      _ = _ := by simp
  have re : (2 : ℝ)^(h+1) * (B.card : ℝ) ≤ (N : ℝ) := calc
    _ ≤ (2 : ℝ)^(h+1) * ((2160 * (5/6 : ℝ) ^ (d-1)) * N) := by gcongr
    _ = ((2 : ℝ)^(h+1) * (2160 * (5/6 : ℝ) ^ (d-1))) * N := by ring
    _ ≤ 1 * N := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := one_mul _
  change 2^(h+1) * B.card ≤ N
  exact_mod_cast re

private theorem offset_square_or_missing {N d n p : ℕ} (hn : 9 ≤ n) (hp : p.Prime)
    (hp17 : 17 < p) (hfail : n.centralBinom.factorization p < (n.descFactorial 9).factorization p)
    (htest : ∀ q : ℕ, q.Prime → 17 < q → N < q^d →
      q ∣ n.descFactorial 9 → q ∣ n.centralBinom) :
    (∃ i < 9, p ^ 2 ∣ n-i) ∨ (∃ i < 9, LowFailure (N+9) d i n) := by
  by_cases htwo : 2 ≤ (n.descFactorial 9).factorization p
  · exact Or.inl (square_offset_of_valuation hn hp hp17 htwo)
  · have hzero : n.centralBinom.factorization p = 0 := by omega
    have hmiss : ¬ p ∣ n.centralBinom := by
      intro hdiv
      have h := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mp hdiv
      omega
    have hpd : p ∣ n.descFactorial 9 := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨i, hi, hhit⟩ := prime_has_offset hp hpd
    have hpow : p^d ≤ N := Nat.le_of_not_gt fun hh => hmiss (htest p hp hp17 hh hpd)
    exact Or.inr ⟨i, hi, hn, p, hp, hp17, by omega, hhit, hmiss⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R2.H1 := by
  intro h d hd
  let Test (N d n : ℕ) : Prop := ∀ p : ℕ, p.Prime → 17 < p → N < p^d →
    p ∣ n.descFactorial 9 → p ∣ n.centralBinom
  let W (N d m : ℕ) : Prop := 9 ≤ m ∧ Test N d m ∧ Test N d (m+9)
  let F (m : ℕ) : Prop := 9 ≤ m ∧ ∀ p : ℕ, p.Prime → 17 < p →
    (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
    ((m+9).descFactorial 9).factorization p ≤ (m+9).centralBinom.factorization p
  change ∃ J : ℕ, ∀ N ≥ J, 2^h * ((range N).filter (fun m => W N d m ∧ ¬ F m)).card ≤ N
  let R (m : ℕ) : Prop := 9 ≤ m ∧ ∃ n ∈ ({m, m+9} : Finset ℕ),
    ∃ p : ℕ, p.Prime ∧ 17 < p ∧ (∃ i < 9, p^2 ∣ n-i) ∧
      n.centralBinom.factorization p < (n.descFactorial 9).factorization p
  obtain ⟨J, hJ⟩ := repeated_failures_rare (2^(h+1))
  refine ⟨max J 9, fun N hN => ?_⟩
  let E := (range N).filter (fun m => W N d m ∧ ¬ F m)
  let A := (range N).filter R
  let B := (range N).filter (SmallFailure N d)
  change 2^h * E.card ≤ N
  have hA : 2^(h+1) * A.card ≤ N := by
    have he : A = @Finset.filter ℕ R (fun m => Classical.propDecidable (R m)) (range N) := by
      ext m
      simp only [A, mem_filter]
    rw [he]
    exact hJ N (by omega)
  have hB : 2^(h+1) * B.card ≤ N := small_failure_budget N h d (by omega) hd
  have cov : E ⊆ A ∪ B := by
    intro m hm
    obtain ⟨mem, yes, no⟩ := mem_filter.mp hm
    obtain ⟨m9, first, second⟩ := yes
    have hbad : ∃ p : ℕ, p.Prime ∧ 17 < p ∧
        (m.centralBinom.factorization p < (m.descFactorial 9).factorization p ∨
        (m+9).centralBinom.factorization p < ((m+9).descFactorial 9).factorization p) := by
      have bad : ¬ ∀ p : ℕ, p.Prime → 17 < p →
          (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
          ((m + 9).descFactorial 9).factorization p ≤ (m + 9).centralBinom.factorization p :=
        fun good => no ⟨m9, good⟩
      simp only [not_forall, not_and_or, not_le] at bad
      obtain ⟨p, hp, hp17, hpbad⟩ := bad
      exact ⟨p, hp, hp17, hpbad⟩
    obtain ⟨p, hp, hp17, bad⟩ := hbad
    have classify (n : ℕ) (hn : 9 ≤ n) (hnset : n ∈ ({m,m+9} : Finset ℕ))
        (hf : n.centralBinom.factorization p < (n.descFactorial 9).factorization p)
        (ht : Test N d n) : m ∈ A ∪ B := by
      rcases offset_square_or_missing hn hp hp17 hf ht with square | ⟨i, hi, low⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem, m9, n, hnset, p, hp, hp17, square, hf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem, n, hnset, i, hi, low⟩)
    rcases bad with bad | bad
    · exact classify m m9 (by simp) bad first
    · exact classify (m+9) (by omega) (by simp) bad second
  apply double_bound ((card_le_card cov).trans (card_union_le A B))
  · simpa only [pow_succ', mul_assoc] using hA
  · simpa only [pow_succ', mul_assoc] using hB
