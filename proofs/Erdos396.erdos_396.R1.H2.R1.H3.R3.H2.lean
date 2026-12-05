import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Fixed-small-prime density for arbitrary descending windows

This file generalizes the fixed length-18 digit-block proof by @kaleidoKurt:
https://github.com/kaleidoKurt/open-math-agents/blob/ce058ab1f995bdb8996dd2d942d25ffd318bb1c2/reductions/Erdos396.erdos_396.R1.H2.R1.H2.R2.lean
The proof mechanism and most helper code are adapted from that source.
The general fixed-window statement is also implicit in @connoranderson's
sparse_local_compare in the proof linked by PR39779:
https://github.com/connoranderson/open-math-agents/blob/6444392693cbd8be0e8ce1283a379997522872c1/proofs/Erdos396.erdos_396.R2.H1.lean

This is a shorter proof of the registered H2 from merged PR42437. The first
accepted proof is @mijuny's PR46188, which retains its first-solve credit.
This candidate was prepared before that proof merged, from the sources above;
no new density theorem or solution of the positive-density joint-run hypothesis
is claimed. The mathematical proof uses only pinned Mathlib. This wrapper
imports the merged parent so OMA.solution has its exact H2 type; exact_density
restates that type without assuming any parent hypothesis.
-/

namespace Erdos396GeneralDensity

open Finset
open scoped Classical

/-- Reducing one less than a multiple gives the largest available residue. -/
theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

theorem valuation_window {p : ℕ} (hp : p.Prime) (n k w : ℕ) (hw : w ≤ n)
    (no : ∀ i < w, ¬ p^k ∣ n-i) : (n.descFactorial w).factorization p ≤ w*k := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hterm : n-w ≠ 0 := by omega
    have last : (n-w).factorization p < k :=
      Nat.lt_of_not_ge (fun h => no w (by omega) ((hp.pow_dvd_iff_le_factorization hterm).mpr h))
    have prev := ih (by omega) (fun i hi => no i (by omega))
    rw [Nat.descFactorial_succ, Nat.factorization_mul hterm (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.coe_add, Pi.add_apply, Nat.succ_mul]
    omega

theorem multiple_count (N q i w : ℕ) (hi : i < w) :
    ((range N).filter (fun n => w ≤ n ∧ q ∣ n-i)).card ≤ N/q+1 := by
  rw [← card_range (N/q+1)]
  apply card_le_card_of_injOn (fun n : ℕ => (n-i)/q)
  · intro n hn
    have := mem_range.mp (mem_filter.mp hn).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show n-i ≤ N by omega)))
  · intro x hx y hy eq
    obtain ⟨_, hxl, dx⟩ := mem_filter.mp hx
    obtain ⟨_, hyl, dy⟩ := mem_filter.mp hy
    have mul := congrArg (fun u : ℕ => u*q) eq
    change (x-i)/q*q = (y-i)/q*q at mul
    rw [Nat.div_mul_cancel dx, Nat.div_mul_cancel dy] at mul
    omega

/- For each fixed prime, high powers divide one of the fixed window factors only rarely.
Low binomial valuations also have density zero: T consecutive maximal digits in
base p supply T carries, and numbers omitting one specified base-p^T digit
occupy a vanishing fraction of every long initial interval. Compare Lemma 2 of
Carl Pomerance, Divisors of the middle binomial coefficient (2015).
-/
set_option maxHeartbeats 4000000 in
theorem window_small_prime_density (w B : ℕ) :
    ∀ C : ℕ, ∃ M : ℕ, ∀ N ≥ M,
      C * ((range N).filter (fun a => ∃ p < B, p.Prime ∧
        (a+w).centralBinom.factorization p <
          ((a+w).descFactorial w).factorization p)).card ≤ N := by
  let Rare (P : ℕ → Prop) : Prop :=
    ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter P).card ≤ N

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
      Rare (fun n => w ≤ n ∧ n.centralBinom.factorization p < (n.descFactorial w).factorization p) := by
    apply (rare_iff _).mpr
    intro C
    let k := 4*w*C+1
    let q := p^k
    have hq : 4*w*C ≤ q := (show 4*w*C ≤ k by dsimp [k]; omega).trans (Nat.lt_pow_self hp.one_lt).le
    have qp : 0 < q := Nat.pow_pos hp.pos
    obtain ⟨L,hL⟩ := (rare_iff _).mp (few_carries hp (w*k)) (2*C)
    refine ⟨max L q, fun N hN => ?_⟩
    let hit (i : ℕ) := (range N).filter (fun n => w ≤ n ∧ q ∣ n-i)
    let large := (range w).biUnion hit
    let low := (range N).filter (fun n => n.centralBinom.factorization p < w*k)
    have big_count : large.card ≤ w*(N/q+1) := by
      apply card_biUnion_le.trans
      simpa [nsmul_eq_mul] using
        sum_le_card_nsmul (range w) (fun i => (hit i).card) (N/q+1)
          (fun i hi => multiple_count N q i w (mem_range.mp hi))
    have ge : 1 ≤ N/q := (Nat.le_div_iff_mul_le qp).mpr (by simpa using (le_max_right L q).trans hN)
    have large_bound : 2*C*large.card ≤ N := calc
      2*C*large.card ≤ 2*C*(w*(N/q+1)) := Nat.mul_le_mul_left _ big_count
      _ ≤ 2*C*(w*(2*(N/q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left w (by omega))
      _ = 4*w*C*(N/q) := by ring
      _ ≤ q*(N/q) := Nat.mul_le_mul_right _ hq
      _ ≤ N := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self N q
    have low_bound : 2*C*low.card ≤ N := hL N ((le_max_left ..).trans hN)
    apply double_bound _ large_bound low_bound
    apply (card_le_card ?_).trans (card_union_le large low)
    intro n hn
    obtain ⟨hr, hnw, fail⟩ := mem_filter.mp hn
    by_cases some : ∃ i < w, q ∣ n-i
    · obtain ⟨i,hi,hit_i⟩ := some
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hr,hnw,hit_i⟩⟩)
    · have upper := valuation_window hp n k w hnw (fun i hi hv => some ⟨i,hi,hv⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hr,fail.trans_le upper⟩)

  have rare_primes_below (b : ℕ) :
      Rare (fun n => ∃ p < b, p.Prime ∧ w ≤ n ∧
        n.centralBinom.factorization p < (n.descFactorial w).factorization p) := by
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


  have proof := rare_shift (rare_primes_below B) w
  apply (rare_iff _).mp (rare_mono proof ?_)
  rintro a ⟨p,hp,pp,fail⟩
  exact ⟨p,hp,pp,by omega,fail⟩

/-- The exact exceptional-set conclusion registered by merged PR 42437,
without depending on any unproved hypothesis. -/
theorem exact_density :
    ∀ L d : ℕ, 0 < d → ∃ M : ℕ, ∀ N ≥ M,
      d * ((range N).filter fun a => ∃ p ∈ range (L+1), p.Prime ∧
        (a+L).centralBinom.factorization p <
          ((a+L).descFactorial L).factorization p).card < N := by
  intro L d hd
  obtain ⟨M,bound⟩ := window_small_prime_density L (L+1) (2*d)
  refine ⟨max M 1,fun N hN => ?_⟩
  have h := bound N ((le_max_left ..).trans hN)
  simp only [mem_range] at *
  rw [Nat.mul_assoc 2 d] at h
  have hn : 0 < N := by omega
  omega

end Erdos396GeneralDensity


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3.H2 :=
  Erdos396GeneralDensity.exact_density


