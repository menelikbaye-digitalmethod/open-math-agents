import OMAReductions.R_oeis_a336431_R1
import Mathlib

/-!
# Practical numbers plus generalized pentagonal numbers (A336431, Conjecture 2)

Zhi-Wei Sun, OEIS A336431 (2020), https://oeis.org/A336431.
Proof and formalization: AndrewG179 (AI-assisted). Practicality argument adapted
from `reductions/oeis-a373443.R1.H2.R1.lean` as credited below.

Choose a centered odd square root of 24*n+1 modulo a dyadic scale. Moving its
representative off multiples of three gives a positive residual 24*t with
2^b dividing t and t at most 2*(2^b)^2. Such t is practical; the square
identity supplies the signed pentagonal index.
-/

namespace A336431Centered

private theorem lift_step (q d x : ℤ) (hq : 0 < q) (hodd : Odd x)
    (hx : |x| ≤ 4*q) (hd : 16*q ∣ d - x^2) :
    ∃ y : ℤ, Odd y ∧ |y| ≤ 4*(q*2) ∧ 16*(q*2) ∣ d-y^2 := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  by_cases he : u % 2 = 0
  · refine ⟨x, hodd, abs_le.mpr ⟨by omega, by omega⟩, u/2, ?_⟩
    have hu' : u = 2*(u/2) := by omega
    calc d - x^2 = 16*q*u := hu
         _ = 16*(q*2)*(u/2) := by linear_combination 16*q*hu'
  · obtain ⟨z,hz⟩ := hodd
    by_cases hs : 0 ≤ x
    · refine ⟨x-8*q, ⟨z-4*q, by omega⟩, abs_le.mpr ⟨by omega,by omega⟩,
              (u+x)/2-2*q, ?_⟩
      have hv : u+x = 2*((u+x)/2) := by omega
      calc d-(x-8*q)^2 = (d-x^2) + 16*q*x-64*q^2 := by ring
           _ = 16*q*(u+x)-64*q^2 := by rw [hu]; ring
           _ = 16*(q*2)*((u+x)/2-2*q) := by linear_combination 16*q*hv
    · refine ⟨x+8*q, ⟨z+4*q, by omega⟩, abs_le.mpr ⟨by omega,by omega⟩,
              (u-x)/2-2*q, ?_⟩
      have hv : u-x = 2*((u-x)/2) := by omega
      calc d-(x+8*q)^2 = (d-x^2) - 16*q*x-64*q^2 := by ring
           _ = 16*q*(u-x)-64*q^2 := by rw [hu]; ring
           _ = 16*(q*2)*((u-x)/2-2*q) := by linear_combination 16*q*hv

private theorem with_odd (n a : ℕ) : ∃ x : ℤ, Odd x ∧ |x| ≤ 4*(2:ℤ)^a ∧
    16*(2:ℤ)^a ∣ 24*(n:ℤ)+1-x^2 := by
  induction a with
  | zero =>
    by_cases h : (n:ℤ)%2 = 0
    · refine ⟨1, ⟨0, by decide⟩, by decide, 3*((n:ℤ)/2), ?_⟩
      norm_num
      omega
    · refine ⟨3, ⟨1, by decide⟩, by decide, 3*((n:ℤ)/2)+1, ?_⟩
      norm_num
      omega
  | succ a ih =>
    obtain ⟨x, ho, hx, hd⟩ := ih
    rw [pow_succ]
    exact lift_step _ _ x (by positivity) ho hx hd

/-- Centered dyadic square-root lift for the discriminant of a generalized pentagonal number. -/
theorem centered (n a : ℕ) : ∃ x : ℤ, |x| ≤ 4*(2:ℤ)^a ∧
    16*(2:ℤ)^a ∣ 24*(n:ℤ)+1-x^2 := by
  obtain ⟨x, _, hx, hd⟩ := with_odd n a
  exact ⟨x, hx, hd⟩

end A336431Centered

namespace A336431Interval

/-- A dyadic square-root representative can be moved away from multiples of three,
while retaining both a dyadic divisor and the required upper bound for the residual. -/
theorem pick (a : ℕ) (D x : ℤ) (lo : (4 * (2:ℤ)^a)^2 < D)
    (hi : D ≤ (8 * (2:ℤ)^a)^2) (hx : |x| ≤ 4*(2:ℤ)^a)
    (hdiv : 16*(2:ℤ)^a ∣ D-x^2) :
    ∃ (b : ℕ) (y : ℤ), (¬ (3:ℤ) ∣ y) ∧ y^2 < D ∧
      (8*(2:ℤ)^b) ∣ (D-y^2) ∧ D-y^2 ≤ 48*((2:ℤ)^b)^2 := by
  let q : ℤ := 2^a
  change (4*q)^2 < D at lo
  change D ≤ (8*q)^2 at hi
  change |x| ≤ 4*q at hx
  have qp : 0 < q := by dsimp [q]; positivity
  have nq : ¬ (3:ℤ) ∣ q := by
    intro h
    have h3 : Prime (3:ℤ) := by norm_num
    have hh := h3.dvd_of_dvd_pow (show (3:ℤ) ∣ 2^a from h)
    norm_num at hh
  let s : ℤ := |x|
  have hs : 0 ≤ s := abs_nonneg _
  have hs' : s ≤ 4*q := hx
  have ss : s^2 = x^2 := sq_abs x
  obtain ⟨k,hk⟩ := hdiv
  change D - x ^ 2 = 16*q*k at hk
  have hs2 : s^2 ≤ (4*q)^2 := by gcongr
  have w (y : ℤ) (hy : ¬ (3:ℤ) ∣ y) (hl : y^2 < D) (hd : 16*q ∣ D-y^2) :
      ∃ (b : ℕ) (z : ℤ), (¬ (3:ℤ) ∣ z) ∧ z^2 < D ∧
        (8*(2:ℤ)^b) ∣ (D-z^2) ∧ D-z^2 ≤ 48*((2:ℤ)^b)^2 := by
    refine ⟨a+1,y,hy,hl,?_,?_⟩
    · rw [pow_succ]; change 8*(q*2) ∣ _; convert hd using 1 <;> ring
    · rw [pow_succ (2:ℤ) a]; change D-y^2 ≤ 48*(q*2)^2
      nlinarith [sq_nonneg y, sq_nonneg q]
  by_cases h3 : (3:ℤ) ∣ s
  · have h8 : ¬ (3:ℤ) ∣ (8*q-s) := by omega
    by_cases big : (8*q-s)^2 < D
    · apply w (8*q-s) h8 big
      refine ⟨k-4*q+s,?_⟩
      nlinarith only [hk,ss]
    by_cases small : D ≤ 48*q^2
    · refine ⟨a,4*q-s,by omega,?_,?_,?_⟩
      · have hle : (4*q-s)^2 ≤ (4*q)^2 := by gcongr <;> omega
        exact hle.trans_lt lo
      · change 8*q ∣ _
        refine ⟨2*k-2*q+s,?_⟩
        nlinarith only [hk,ss]
      · change D-(4*q-s)^2 ≤ 48*q^2
        nlinarith [sq_nonneg (4*q-s)]
    · have hslt : s < 2*q := by
        by_contra! h
        have hle : (8*q-s)^2 ≤ (6*q)^2 := by gcongr <;> omega
        nlinarith [sq_nonneg q]
      refine ⟨a,4*q+s,by omega,?_,?_,?_⟩
      · have hle : (4*q+s)^2 ≤ (6*q)^2 := by gcongr <;> omega
        nlinarith [sq_nonneg q]
      · change 8*q ∣ _
        refine ⟨2*k-2*q-s,?_⟩
        nlinarith only [hk,ss]
      · change D-(4*q+s)^2 ≤ 48*q^2
        nlinarith [mul_nonneg qp.le hs, sq_nonneg s]
  · apply w s h3 (hs2.trans_lt lo)
    exact ⟨k,by linarith only [ss,hk]⟩

end A336431Interval

namespace A336431Scale

/-- Every positive input lies in one of the half-open dyadic square intervals.
Increasing n adds 24. When the old upper endpoint is crossed, doubling q
makes that old endpoint the new strict lower endpoint. -/
theorem exists_scale (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, let q : ℤ := 2 ^ a
             (4*q)^2 < 24*(n:ℤ)+1 ∧ 24*(n:ℤ)+1 ≤ (8*q)^2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨0, by norm_num⟩
    obtain ⟨a, hlo, hhi⟩ := ih (by omega)
    let q : ℤ := 2 ^ a
    change (4*q)^2 < 24*(n:ℤ)+1 at hlo
    change 24*(n:ℤ)+1 ≤ (8*q)^2 at hhi
    have hq : (0 : ℤ) < q := by dsimp [q]; positivity
    have hqpos : (0 : ℤ) < q^2 := by positivity
    have hq' : 1 ≤ q^2 := by omega
    by_cases hs : 24*((n:ℤ)+1)+1 ≤ (8*q)^2
    · refine ⟨a, ?_⟩
      change (4*q)^2 < 24*((n+1 : ℕ):ℤ)+1 ∧ 24*((n+1 : ℕ):ℤ)+1 ≤ (8*q)^2
      push_cast
      exact ⟨by linarith, hs⟩
    · refine ⟨a+1, ?_⟩
      dsimp only
      rw [pow_succ (2:ℤ) a]
      change (4*(q*2))^2 < 24*((n+1 : ℕ):ℤ)+1 ∧ 24*((n+1 : ℕ):ℤ)+1 ≤ (8*(q*2))^2
      push_cast
      constructor <;> nlinarith

end A336431Scale

/- Practical-factor interface for Sun A336431. Practical closure from
  reductions/oeis-a373443.R1.H2.R1.lean, A373443Bridge (in turn adapted from
  @timzbinden08-afk's proof of A373421; Margenstern's multiplier lemma).
  Dyadic comparison and inclusive-endpoint adapter: AndrewG179 / comb-4. -/
namespace A336431Dyadic
private def StrictPractical (x : ℕ) : Prop :=
  0 < x ∧ ∀ m : ℕ, m < x → ∃ s ⊆ x.divisors, ∑ d ∈ s, d = m
-- Adapted to the strict (< m) practicality predicate from @timzbinden08-afk's
-- proofs/oeis-a373421.R1.H2.R1.H1.lean, complete_subsetSum and practical_mul.
-- The multiplier argument is Margenstern's lemma (Somu--Tran, Lemma 4).
lemma coinSum (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

lemma divsCover {m : ℕ} (hm : StrictPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N := by
  apply coinSum _ _ _ hN
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    refine Finset.mem_filter.mpr ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

lemma pracMul {m n : ℕ} (hm : StrictPractical m) (hn0 : 0 < n)
    (hn : n ≤ (∑ d ∈ m.divisors, d) + 1) : StrictPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr (by simpa only [Nat.mul_comm] using hN)
  obtain ⟨R, hR, hRs⟩ := divsCover hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma twoPrac (a : ℕ) : StrictPractical (2 ^ a) := by
  induction a with
  | zero =>
    rw [pow_zero]
    refine ⟨by decide, ?_⟩
    intro m hm
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | succ a ih =>
    rw [pow_succ]
    apply pracMul ih (by decide)
    have h : 1 ≤ ∑ d ∈ (2 ^ a).divisors, d := Finset.single_le_sum
      (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) (Nat.one_mem_divisors.mpr ih.1.ne')
    omega


-- The result is written with the verbatim unfolded A336431 `isPractical` body.
theorem dyadic (a t : ℕ) (hdiv : 2^a ∣ t) (hpos : 0<t) (hupper : t ≤ 2*(2^a)^2) :
    0 < t ∧ ∀ m : ℕ, m ≤ t → ∃ s : Finset ℕ, s ⊆ t.divisors ∧ m = ∑ i ∈ s, i := by
  obtain ⟨u,rfl⟩ := hdiv
  have hq : 0 < 2^a := by positivity
  have hu : 0 < u := Nat.pos_of_mul_pos_left hpos
  have hprod : 2^a * u ≤ 2^a * (2 * 2^a) := by nlinarith [hupper]
  have hule : u ≤ 2 * 2^a := le_of_mul_le_mul_left hprod hq
  have hsig : (∑ d ∈ (2^a).divisors, d) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 2)]
    have hg := geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 2) (a+1)
    simpa using hg
  have hstrict : StrictPractical (2^a * u) := pracMul (twoPrac a) hu (by rw [hsig, pow_succ]; omega)
  refine ⟨hpos, ?_⟩
  intro m hm
  rcases lt_or_eq_of_le hm with hm' | rfl
  · obtain ⟨s, hs, es⟩ := hstrict.2 _ hm'
    exact ⟨s, hs, es.symm⟩
  · exact ⟨{2^a*u}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_rfl,hpos.ne'⟩), by simp⟩
end A336431Dyadic

namespace A336431Convert

/-- Arithmetic interface matching the dyadic interval lemma for A336431. -/
theorem convert (n b : ℕ) (x : ℤ) (h3 : ¬ (3 : ℤ) ∣ x)
    (hlt : x^2 < 24*(n:ℤ)+1)
    (hd : (8*(2:ℤ)^b) ∣ (24*(n:ℤ)+1-x^2))
    (hbound : 24*(n:ℤ)+1-x^2 ≤ 48*((2:ℤ)^b)^2) :
    ∃ (t : ℕ) (k : ℤ), 0 < t ∧ 2^b ∣ t ∧ t ≤ 2*(2^b)^2 ∧
      (n:ℤ) = t + k*(3*k-1)/2 := by
  obtain ⟨z, hz⟩ := hd
  have hxodd : x % 2 = 1 := by
    by_contra h
    obtain ⟨u,hu⟩ : ∃ u : ℤ, x = 2*u := ⟨x/2, by omega⟩
    have e : 1 = 2 * (2*u^2 + 4*((2:ℤ)^b*z)-12*(n:ℤ)) := by rw [hu] at hz; linarith only [hz]
    omega
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x^2 = (6*k-1)^2 := by
    by_cases hx : x % 6 = 5
    · use (x+1)/6
      congr 1
      omega
    · use (1-x)/6
      have hm : x % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
      have hm0 : 0 ≤ x % 6 := Int.emod_nonneg _ (by decide)
      have hd2 : (x % 6) % 2 = 1 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:ℤ) ∣ 6), hxodd]
      have hn3 : x % 6 ≠ 3 := by
        intro hh
        apply h3
        exact ⟨2*(x/6)+1, by omega⟩
      have hx1 : x % 6 = 1 := by omega
      have e : 6*((1-x)/6)-1 = -x := by omega
      rw [e]; ring
  have heven : (k*(3*k-1)) % 2 = 0 := by
    rw [Int.mul_emod, Int.sub_emod, Int.mul_emod 3 k]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h|h <;> norm_num [h]
  let p := k*(3*k-1)/2
  have hp : 2*p = k*(3*k-1) := by dsimp [p]; omega
  have hD : 24*(n:ℤ)+1-x^2 = 24*((n:ℤ)-p) := by nlinarith only [hk, hp]
  have htpos : 0 < (n:ℤ)-p := by omega
  have hdiv : (2:ℤ)^b ∣ 3*((n:ℤ)-p) := by refine ⟨z, ?_⟩; rw [hD] at hz; linarith only [hz]
  have hc : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have hcop : IsCoprime ((2:ℤ)^b) 3 := by exact hc.pow_left
  have hd' := hcop.dvd_of_dvd_mul_left hdiv
  let t := ((n:ℤ)-p).toNat
  have ht : (t:ℤ) = (n:ℤ)-p := Int.toNat_of_nonneg (by omega)
  refine ⟨t,k,?_,?_,?_,?_⟩
  · omega
  · rw [← ht] at hd'; exact_mod_cast hd'
  · have hle : (t:ℤ) ≤ 2*((2:ℤ)^b)^2 := by linarith only [hbound,hD,ht]
    exact_mod_cast hle
  · change (n:ℤ) = t + p; omega

end A336431Convert

theorem OMA.solution : OMA.R_oeis_a336431_R1.H2 := by
  intro n hn
  obtain ⟨a,hlo,hhi⟩ := A336431Scale.exists_scale n hn
  obtain ⟨x,hx,hd⟩ := A336431Centered.centered n a
  obtain ⟨b,y,h3,hlt,hdy,hub⟩ := A336431Interval.pick a (24*(n:ℤ)+1) x hlo hhi hx hd
  obtain ⟨t,k,ht,htd,htu,he⟩ := A336431Convert.convert n b y h3 hlt hdy hub
  exact ⟨t,A336431Dyadic.dyadic b t htd ht htu,k,he⟩
