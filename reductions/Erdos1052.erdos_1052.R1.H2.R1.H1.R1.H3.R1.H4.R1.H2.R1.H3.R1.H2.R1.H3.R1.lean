import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Finiteness via simple primes and short supply paths.

For a unitary perfect n write P for its odd primes occurring exactly once.
The first open estimate asks how many of these can be at most |P|.
For a fixed cutoff L the second estimate counts only repeated components
below L² which send to no simple prime either directly or through an
odd component of exponent at most four. Its budget is independent of L,
but the point past which it applies may depend on L.

The first and second hops can be charged at multiplicities one and four.
A tail of repeated prime powers costs O(1/L) uniformly in n. Prime sparsity
makes the reciprocal loss of the simple factors above |P| tend to zero as
|P| grows; if |P| stays bounded we retain all of P instead. A gap for
finite rational products and the unitary product identity then rule out
unbounded 2-adic valuation. The 17-adic supplier also forces fifty repeated
odd factors before either counting estimate is needed.
-/

namespace Equipo2Gap

/- The private auxiliary lemmas tail_loss, separation and head_gap below are by
@Pixelstorm44 in reductions/Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.lean. -/

-- U and V are the numerator and denominator of the partial product.
private theorem tail_loss (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hx : ∀ p ∈ s, x ≤ f p) :
    x * (∏ p ∈ s, (f p+1)) ≤ x * (∏ p ∈ s, f p) + s.card * (∏ p ∈ s, (f p+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    have hi := ih (fun z hz => hx z (Finset.mem_insert_of_mem hz))
    have hxy := hx y (Finset.mem_insert_self ..)
    simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
    nlinarith only [Nat.mul_le_mul_right (f y) hi,
      Nat.mul_le_mul_right (∏ z ∈ s, (f z+1)) (show x ≤ f y+1 by omega),
      Nat.zero_le (s.card * ∏ z ∈ s, (f z+1))]

/-- Products of bounded length lying strictly below a fixed positive rational
have a uniform gap from it, even if the components are unbounded. -/
private theorem separation (k M : ℕ) : ∃ C : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ),
    s.card ≤ k → a ≤ M → b ≤ M →
    let U := ∏ p ∈ s, (f p+1)
    let V := ∏ p ∈ s, f p
    a*U < b*V → U ≤ C*(b*V-a*U) := by
  induction k generalizing M with
  | zero =>
    refine ⟨1, fun s f a b hk _ _ => ?_⟩
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [Finset.prod_empty, mul_one, one_mul]
    omega
  | succ k ih =>
    let T := 2*(k+1)*M
    obtain ⟨C,hC⟩ := ih (M*(T+1))
    refine ⟨max 2 ((T+1)*C), fun s f a b hk ha hb => ?_⟩
    dsimp only
    intro h
    by_cases hex : ∃ p ∈ s, f p ≤ T
    · obtain ⟨p,hp,hpT⟩ := hex
      rw [← Finset.mul_prod_erase s (fun i => f i+1) hp,
          ← Finset.mul_prod_erase s f hp] at h ⊢
      have hrem := hC (s.erase p) f (a*(f p+1)) (b*f p)
        (by rw [Finset.card_erase_of_mem hp]; omega)
        (Nat.mul_le_mul ha (by omega)) (Nat.mul_le_mul hb (by omega))
        (by simpa only [mul_assoc] using h)
      have hmul := Nat.mul_le_mul (show f p+1 ≤ T+1 by omega) hrem
      simp only [mul_assoc] at *
      exact hmul.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..))
    · let U := ∏ p ∈ s, (f p+1)
      let V := ∏ p ∈ s, f p
      change a*U < b*V at h
      change U ≤ _*(b*V-a*U)
      have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
      have hab : a < b := by
        by_contra! hba
        exact (not_lt_of_ge (Nat.mul_le_mul hba hVU)) h
      have hcut := Nat.mul_le_mul_left (2*(k+1)) hb
      have hg := tail_loss s f (2*b*(k+1)) (fun p hp => by
        have hn : ¬ f p ≤ T := fun h => hex ⟨p,hp,h⟩
        dsimp [T] at hn
        nlinarith only [hn,hcut])
      change 2*b*(k+1)*U ≤ 2*b*(k+1)*V+s.card*U at hg
      have hcancel : (k+1)*(2*b*U) ≤ (k+1)*(2*b*V+U) := by
        nlinarith only [hg,Nat.mul_le_mul_right U hk]
      have h2 := Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos k)
      have h3 := Nat.mul_le_mul_right U (show a+1 ≤ b from hab)
      have hd := Nat.sub_add_cancel (Nat.le_of_lt h)
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left 2 ((T+1)*C)))
      nlinarith only [h2,h3,hd]


private theorem head_gap (k : ℕ) : ∃ δ : ℚ, 0 < δ ∧
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
    (1/2 : ℚ) < ∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1)) →
    1/2 + δ ≤ ∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1)) := by
  obtain ⟨C,hC⟩ := separation k 2
  refine ⟨1/(2*((C:ℚ)+1)),by positivity,?_⟩
  intro s f hk
  let u := ∏ p ∈ s, (f p + 1)
  let v := ∏ p ∈ s, f p
  have up : 0 < u := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have uq : (0:ℚ) < u := by exact_mod_cast up
  have eq : (∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1))) = (v:ℚ)/u := by
    simp [u,v,Finset.prod_div_distrib]
  rw [eq]
  intro gt
  have gt' := (lt_div_iff₀ uq).mp gt
  have h : u < 2*v := by exact_mod_cast (show (u:ℚ) < 2*v by linarith)
  have sep := hC s f 1 2 hk (by decide) (by decide) (by simpa [u,v] using h)
  change u ≤ C*(2*v-1*u) at sep
  simp only [one_mul] at sep
  have qsep : (u:ℚ) ≤ (C:ℚ)*(2*(v:ℚ)-u) := by
    have q := (Nat.cast_le (α:=ℚ)).mpr sep
    simpa only [Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_ofNat] using q
  have hCpos : (0:ℚ) < (C:ℚ)+1 := by positivity
  rw [le_div_iff₀ uq]
  field_simp
  nlinarith only [qsep,gt']


/-- Removing at most k components from a perfect product leaves a uniformly positive loss. -/
theorem tail_gap (k : ℕ) : ∃ K : ℕ, 1 ≤ K ∧ ∀ (P s : Finset ℕ) (f : ℕ → ℕ),
    s ⊆ P → s.card ≤ k → (P \ s).Nonempty → (∀ p ∈ P, 0 < f p) →
    (∏ p ∈ P, ((f p : ℚ) / (f p + 1))) = 1/2 →
    1 < (K : ℚ) * (1 - ∏ p ∈ P \ s, ((f p : ℚ) / (f p + 1))) := by
  obtain ⟨δ, hδ, gap⟩ := head_gap k
  obtain ⟨K, hK⟩ := exists_nat_gt (1/δ)
  have kp : 0 < K := by
    by_contra! hz
    simp only [Nat.le_zero.mp hz, Nat.cast_zero] at hK
    linarith [show (0:ℚ) < 1/δ by positivity]
  refine ⟨K,kp,?_⟩
  intro P s f sub card ne fp full
  let w (p : ℕ) : ℚ := (f p : ℚ) / (f p + 1)
  have w0 (p : ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have w1 (p : ℕ) : w p < 1 := by
    dsimp [w]
    apply (div_lt_one (by positivity)).mpr
    linarith
  have headpos : 0 < ∏ p ∈ s, w p := Finset.prod_pos fun p hp =>
    div_pos (by exact_mod_cast fp p (sub hp)) (by positivity)
  have headle : ∏ p ∈ s, w p ≤ 1 :=
    Finset.prod_le_one (fun p _ => w0 p) (fun p _ => (w1 p).le)
  obtain ⟨p,hp⟩ := ne
  have restle : ∏ z ∈ (P \ s).erase p, w z ≤ 1 :=
    Finset.prod_le_one (fun z _ => w0 z) (fun z _ => (w1 z).le)
  have taillt : ∏ z ∈ P \ s, w z < 1 := by
    rw [← Finset.mul_prod_erase _ w hp]
    exact (mul_le_of_le_one_right (w0 p) restle).trans_lt (w1 p)
  have split : (∏ p ∈ s, w p) * (∏ p ∈ P \ s, w p) = 1/2 := by
    rw [mul_comm,Finset.prod_sdiff sub]; exact full
  have headgt : (1/2 : ℚ) < ∏ p ∈ s, w p := by
    rw [← split]; exact mul_lt_of_lt_one_right headpos taillt
  have hg := gap s f card headgt
  change 1/2+δ ≤ ∏ p ∈ s, w p at hg
  have loss : δ ≤ 1 - ∏ p ∈ P \ s, w p := by
    nlinarith only [split,hg,mul_nonneg (sub_nonneg.mpr headle) (sub_nonneg.mpr taillt.le)]
  have one := (div_lt_iff₀ hδ).mp hK
  exact one.trans_le (mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg K))

end Equipo2Gap

/-! A weighted version of the tail-loss induction of @Pixelstorm44 and its
application to a tail split at a constant multiple of the exponent. -/

namespace Equipo2SimpleTail

/-- The weight can vary between components. -/
theorem weighted {ι : Type*} (t : Finset ι) (f w : ι → ℕ) (x : ℕ)
    (hw : ∀ p ∈ t, x ≤ w p * (f p+1)) :
    x * (∏ p ∈ t, (f p+1)) ≤
      x * (∏ p ∈ t, f p) + (∑ p ∈ t, w p) * (∏ p ∈ t, (f p+1)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    have h := ih (fun q hq => hw q (Finset.mem_insert_of_mem hq))
    have h1 := hw p (Finset.mem_insert_self ..)
    simp only [Finset.prod_insert hp, Finset.sum_insert hp]
    nlinarith only [Nat.mul_le_mul_right (f p) h,
      Nat.mul_le_mul_right (∏ q ∈ t, (f q+1)) h1,
      Nat.zero_le ((∑ q ∈ t, w q) * ∏ q ∈ t, (f q+1))]

/-- Take K = 4(C+1) to get the coefficient in the finite separation estimate. -/
theorem two_band {ι : Type*} (t : Finset ι) (f : ι → ℕ) (a K : ℕ)
    (ha : 2 ≤ a) (hK : 1 ≤ K) (hlo : ∀ p ∈ t, a ≤ f p)
    (hlen : t.card ≤ a+2)
    (hnear : (t.filter (fun p => f p < 4*K*a)).card ≤ a/(2*K)) :
    K * ((∏ p ∈ t, (f p+1)) - ∏ p ∈ t, f p) ≤ ∏ p ∈ t, (f p+1) := by
  classical
  let N := t.filter (fun p => f p < 4*K*a)
  let w (p : ι) := if f p < 4*K*a then 4*K else 1
  let U := ∏ p ∈ t, (f p+1)
  let V := ∏ p ∈ t, f p
  have hsum : (∑ p ∈ t, w p) ≤ 4*a := by
    have he : (∑ p ∈ t, w p) = N.card*(4*K) + (t.filter (fun p => ¬f p < 4*K*a)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not t (fun p => f p < 4*K*a) w]
      congr 1
      · calc
          _ = ∑ _p ∈ N, 4*K := Finset.sum_congr rfl (fun p hp => if_pos (Finset.mem_filter.mp hp).2)
          _ = _ := by simp
      · calc
          _ = ∑ _p ∈ t.filter (fun p => ¬f p < 4*K*a), 1 :=
            Finset.sum_congr rfl (fun p hp => if_neg (Finset.mem_filter.mp hp).2)
          _ = _ := by simp
    have nc : N.card*(2*K) ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < 2*K)).mp hnear
    have fc := Finset.card_filter_le t (fun p => ¬f p < 4*K*a)
    rw [he]
    nlinarith only [nc, fc, hlen,ha]
  have h := weighted t f w (4*K*a) (by
    intro p hp
    by_cases h : f p < 4*K*a
    · simp only [w,if_pos h]
      exact Nat.mul_le_mul_left _ (by have := hlo p hp; omega)
    · simp only [w,if_neg h,one_mul]
      omega)
  change 4*K*a*U ≤ 4*K*a*V + (∑ p ∈ t,w p)*U at h
  have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
  have hdiff := Nat.sub_add_cancel hVU
  have total : (4*a)*(K*(U-V)) ≤ (4*a)*U := by
    nlinarith only [Nat.mul_le_mul_right U hsum,h,congrArg (fun z : ℕ => 4*K*a*z) hdiff]
  exact Nat.le_of_mul_le_mul_left total (by omega)

theorem two_band_rat {ι : Type*} (t : Finset ι) (f : ι → ℕ) (a K : ℕ)
    (ha : 2 ≤ a) (hK : 1 ≤ K) (hlo : ∀ p ∈ t, a ≤ f p)
    (hlen : t.card ≤ a+2)
    (hnear : (t.filter (fun p => f p < 4*K*a)).card ≤ a/(2*K)) :
    (K:ℚ) * (1 - ∏ p ∈ t, ((f p:ℚ) / (f p + 1:ℚ))) ≤ 1 := by
  have h := two_band t f a K ha hK hlo hlen hnear
  have hVU : (∏ p ∈ t, f p) ≤ ∏ p ∈ t, (f p+1) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
  have h' : (K:ℚ) * ((∏ p ∈ t, (f p+1:ℚ)) - ∏ p ∈ t, (f p:ℚ)) ≤
      ∏ p ∈ t, (f p+1:ℚ) := by exact_mod_cast (Nat.cast_sub (R := ℚ) hVU ▸
        (show (K:ℚ) * (((∏ p ∈ t, (f p+1))-(∏ p ∈ t, f p) : ℕ):ℚ) ≤ (∏ p ∈ t, (f p+1) : ℕ) by
          exact_mod_cast h))
  have pos : 0 < ∏ p ∈ t, (f p+1:ℚ) := Finset.prod_pos (fun _ _ => by positivity)
  rw [Finset.prod_div_distrib]
  field_simp
  linarith

open Filter

/-- Chebyshev's estimate for a linearly rescaled argument, with a natural-number threshold. -/
theorem prime_sparsity (d e : ℕ) :
    ∃ A : ℕ, ∀ a ≥ A, e * Nat.primeCounting (d*a) ≤ a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, by simp⟩
  obtain ⟨x, hx⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  obtain ⟨y, hy⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (((e : ℝ)*d+1)*(Real.log 4+1)))
  obtain ⟨A, hA⟩ := exists_nat_ge (max x y)
  refine ⟨A, fun a ha => ?_⟩
  let m := d*a
  have ham : a ≤ m := Nat.le_mul_of_pos_left _ hd
  have large : max x y ≤ (m : ℝ) := hA.trans (by exact_mod_cast ha.trans ham)
  have pc := hx (m : ℝ) ((le_max_left ..).trans large)
  have lg := hy (m : ℝ) ((le_max_right ..).trans large)
  rw [Nat.floor_natCast] at pc
  have cpos : 0 < Real.log 4+1 := by positivity
  have mpos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le (by positivity) lg
  have pc' := (le_div_iff₀ mpos).mp pc
  have lg' := mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ) ≤ Nat.primeCounting m)
  have bound : (e:ℝ)*d*Nat.primeCounting m ≤ m := by
    apply le_of_mul_le_mul_left (a := Real.log 4+1) _ cpos
    nlinarith only [pc', lg', mul_nonneg cpos.le (Nat.cast_nonneg (Nat.primeCounting m) : (0:ℝ) ≤ _)]
  have nbound : d * (e * Nat.primeCounting m) ≤ d * a := by
    have := (show e*d*Nat.primeCounting m ≤ m by exact_mod_cast bound)
    simpa only [m, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
  exact Nat.le_of_mul_le_mul_left nbound hd


/-- Above the cardinality cutoff, a finite set of primes loses uniformly little
of its reciprocal abundancy product as its cardinality tends to infinity. -/
theorem simple_tail (K : ℕ) (hK : 1 ≤ K) :
    ∃ N : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → N ≤ P.card →
      (K:ℚ) * (1 - ∏ p ∈ P.filter (fun p => P.card < p), ((p:ℚ)/(p+1:ℚ))) ≤ 1 := by
  obtain ⟨A,hA⟩ := prime_sparsity (4*K) (2*K)
  refine ⟨max A 2, fun P hp hlarge => ?_⟩
  let m := P.card
  let t := P.filter (fun p => m < p)
  have hm : 2 ≤ m := (le_max_right _ _).trans hlarge
  have hcount := hA m ((le_max_left ..).trans hlarge)
  apply two_band_rat t id m K hm hK
  · intro p h
    exact (Finset.mem_filter.mp h).2.le
  · exact (Finset.card_filter_le ..).trans (Nat.le_add_right _ 2)
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*K)).mpr
    have hsub : (t.filter (fun p => p < 4*K*m)) ⊆ Nat.primesLE (4*K*m) := by
      intro p h
      obtain ⟨ht,hlt⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primesLE.mpr ⟨hlt.le, hp p (Finset.mem_filter.mp ht).1⟩
    have bound := Finset.card_le_card hsub
    rw [Nat.primesLE_card_eq_primeCounting] at bound
    exact (Nat.mul_le_mul_right (2*K) bound).trans (by simpa [Nat.mul_comm] using hcount)

end Equipo2SimpleTail

/-! A uniform reciprocal tail for repeated prime powers; no primality assumption is needed. -/
namespace Equipo2RepeatedTail
open Finset

private theorem square_tail (S : Finset ℕ) : ∀ L : ℕ, 1≤L → (∀ p∈S, L<p) →
    ∑ p∈S, (1:ℚ)/(p:ℚ)^2 ≤ 1/(L:ℚ) := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro L h _
    simp only [sum_empty]
    positivity
  | insert p S min ih =>
    intro L h bound
    have lp := bound p (mem_insert_self _ _)
    have hq : (L:ℚ)<p := by exact_mod_cast lp
    have hp : (1:ℚ)≤L := by exact_mod_cast h
    have gap : (L:ℚ)+1≤p := by exact_mod_cast lp
    have t := ih p (by omega) min
    rw [sum_insert (fun hn => (lt_irrefl p) (min p hn))]
    apply (add_le_add_right t _).trans
    have ppos : (0:ℚ)<p := by linarith
    have lpos : (0:ℚ)<L := by linarith
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr gap) (le_of_lt ppos)]

/-- For distinct positive bases and exponents at least two, the sum of
reciprocals of powers at least L² is at most 2/L, uniformly in the support. -/
theorem sum_reciprocal_high_powers (P : Finset ℕ) (e : ℕ → ℕ) (L : ℕ) (hL : 1≤L)
    (hP : ∀ p∈P, 0<p ∧ 2≤e p ∧ L^2≤p^(e p)) :
    ∑ p∈P, (1:ℚ)/(p:ℚ)^(e p) ≤ 2/(L:ℚ) := by
  let small := P.filter (fun p => p≤L)
  let large := P.filter (fun p => ¬p≤L)
  have lp : (0:ℚ)<L := by exact_mod_cast (by omega : 0<L)
  have card : small.card ≤ L := by
    have sub : small ⊆ Icc 1 L := by
      intro p hp
      obtain ⟨pp,b⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(hP p pp).1,b⟩
    simpa using card_le_card sub
  have low : ∑ p∈small, (1:ℚ)/(p:ℚ)^(e p) ≤ 1/(L:ℚ) := calc
    _ ≤ ∑ _p∈small, (1:ℚ)/(L:ℚ)^2 := by
      apply sum_le_sum
      intro p hp
      have ht : (L:ℚ)^2 ≤ (p:ℚ)^e p := by exact_mod_cast (hP p (mem_filter.mp hp).1).2.2
      exact one_div_le_one_div_of_le (by positivity) ht
    _ ≤ (L:ℚ)*(1/(L:ℚ)^2) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = 1/(L:ℚ) := by field_simp
  have high : ∑ p∈large, (1:ℚ)/(p:ℚ)^(e p) ≤ 1/(L:ℚ) := calc
    _ ≤ ∑ p∈large, (1:ℚ)/(p:ℚ)^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pos,ge,_⟩ := hP p (mem_filter.mp hp).1
      have h : (1:ℚ)≤p := by exact_mod_cast pos
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h ge)
    _ ≤ _ := square_tail large L hL (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
  rw [← sum_filter_add_sum_filter_not P (fun p => p≤L)]
  exact (add_le_add low high).trans_eq (by ring)


end Equipo2RepeatedTail

/-! Combining binary, simple and repeated losses for an arbitrary choice of finite heads. -/
namespace Equipo2Glue
open Finset

private theorem loss_sum (S : Finset ℕ) (f : ℕ → ℚ) (nonneg : ∀ p, 0≤f p)
    (unit : ∀ p, f p≤1) : 1-∏ p∈S, f p ≤ ∑ p∈S, (1-f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hg ih =>
    rw [prod_insert hg,sum_insert hg]
    have prod_one : ∏ p∈S, f p ≤ 1 := prod_le_one (fun p _ => nonneg p) (fun p _ => unit p)
    nlinarith [mul_nonneg (sub_nonneg.mpr (unit p)) (sub_nonneg.mpr prod_one)]

/-- The complement of any chosen simple and repeated heads contains two and has
scaled reciprocal-product deficit at most one under the two tail hypotheses. -/
theorem head_tail_glue {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {P R S0 R0 : Finset ℕ}
    (hP : P = n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (hR : R = n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1))
    (sSub : S0 ⊆ P) (rSub : R0 ⊆ R) (ha : 8*K < padicValNat 2 n)
    (simple : (4*K:ℚ)*(1-∏ p∈P\S0, (p:ℚ)/(p+1:ℚ)) ≤ 1)
    (threshold : ∀ p∈R\R0, (8*K)^2 ≤ p^n.factorization p) :
    (S0∪R0) ⊆ n.primeFactors ∧ 2∈n.primeFactors\(S0∪R0) ∧
    (K:ℚ)*(1-∏ p∈n.primeFactors\(S0∪R0),
      ((p:ℚ)^n.factorization p)/((p:ℚ)^n.factorization p+1)) ≤ 1 := by
  classical
  have pm (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by simp [hP]
  have rm (p : ℕ) : p∈R ↔ p∈n.primeFactors ∧ p≠2 ∧ n.factorization p≠1 := by simp [hR]
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (dvd_iff_padicValNat_ne_zero hn.2.ne').mpr (by omega : padicValNat 2 n≠0),hn.2.ne'⟩
  have outS : 2∉P := fun h => ((pm 2).mp h).2.1 rfl
  have outR : 2∉R := fun h => ((rm 2).mp h).2.1 rfl
  have out : 2∉S0∪R0 := by
    intro h
    rcases mem_union.mp h with h|h
    · exact outS (sSub h)
    · exact outR (rSub h)
  refine ⟨union_subset (fun p h => ((pm p).mp (sSub h)).1) (fun p h => ((rm p).mp (rSub h)).1),
    mem_sdiff.mpr ⟨h2,out⟩,?_⟩
  by_cases zero : K=0
  · simp [zero]
  have kpos : (0:ℚ)<K := by exact_mod_cast (Nat.pos_of_ne_zero zero)
  let f (p : ℕ) : ℚ := (p:ℚ)^n.factorization p
  let w (p : ℕ) : ℚ := f p/(f p+1)
  have f0 (p : ℕ) : 0≤f p := by unfold f; positivity
  have w0 (p : ℕ) : 0≤w p := div_nonneg (f0 p) (by linarith [f0 p])
  have w1 (p : ℕ) : w p ≤ 1 := (div_le_one (by linarith [f0 p])).mpr (by linarith)
  have diff (p : ℕ) : 1-w p = 1/(f p+1) := by
    have : 0 < f p+1 := by linarith [f0 p]
    unfold w
    field_simp
    ring
  have pack : n.primeFactors\(S0∪R0)=insert 2 ((P\S0)∪(R\R0)) := by
    ext p
    have ps := pm p
    have rs := rm p
    have ss : p∈S0 → p∈P := fun h => sSub h
    have rr : p∈R0 → p∈R := fun h => rSub h
    simp only [mem_sdiff,mem_union,mem_insert]
    by_cases two : p=2 <;> by_cases exp : n.factorization p=1 <;> grind
  have no2 : 2∉(P\S0)∪(R\R0) := by simp [outS,outR]
  have dis : Disjoint (P\S0) (R\R0) := by
    rw [Finset.disjoint_left]
    intro p a b
    exact ((rm p).mp (mem_sdiff.mp b).1).2.2 (((pm p).mp (mem_sdiff.mp a).1).2.2)
  let u := ∏ p∈P\S0, w p
  let v := ∏ p∈R\R0, w p
  have su : (4*K:ℚ)*(1-u)≤1 := by
    have eq : u = ∏ p∈P\S0, (p:ℚ)/(p+1:ℚ) := by
      apply prod_congr rfl
      intro p hp
      simp [w,f,((pm p).mp (mem_sdiff.mp hp).1).2.2]
    simpa only [eq] using simple
  have detail (p : ℕ) (hp : p∈R\R0) : 0<p ∧ 2≤n.factorization p ∧
      (8*K)^2≤p^n.factorization p := by
    obtain ⟨pmem,_,nonsimple⟩ := (rm p).mp (mem_sdiff.mp hp).1
    have pp := Nat.prime_of_mem_primeFactors pmem
    have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pmem)
    exact ⟨pp.pos,by omega,threshold p hp⟩
  have vr : 1-v ≤ 2/(8*(K:ℚ)) := calc
    1-v ≤ ∑ p∈R\R0, (1-w p) := loss_sum _ w w0 w1
    _ ≤ ∑ p∈R\R0, 1/f p := by
      apply sum_le_sum
      intro p hp
      rw [diff]
      have fp : 0<f p := by
        unfold f
        exact pow_pos (by exact_mod_cast (detail p hp).1) _
      exact one_div_le_one_div_of_le fp (by linarith)
    _ ≤ _ := by
      have ht := Equipo2RepeatedTail.sum_reciprocal_high_powers (R\R0) (fun p => n.factorization p)
        (8*K) (by omega) detail
      simpa only [f,Nat.cast_mul,Nat.cast_ofNat] using ht
  have vr' : (4*K:ℚ)*(1-v)≤1 := by
    have h := (le_div_iff₀ (by positivity)).mp vr
    nlinarith
  have b : (4*K:ℚ)*(1-w 2)≤1 := by
    rw [diff,mul_div_assoc'] 
    apply (div_le_one (by linarith [f0 2])).mpr
    have a := (padicValNat 2 n).lt_two_pow_self
    have need : 4*K ≤ 2^(n.factorization 2) := by rw [Nat.factorization_def n Nat.prime_two]; omega
    have hq : 4*(K:ℚ) ≤ f 2 := by unfold f; exact_mod_cast need
    linarith
  have u0 : 0≤u := prod_nonneg (fun p _ => w0 p)
  have u1 : u≤1 := prod_le_one (fun p _ => w0 p) (fun p _ => w1 p)
  have v0 : 0≤v := prod_nonneg (fun p _ => w0 p)
  have v1 : v≤1 := prod_le_one (fun p _ => w0 p) (fun p _ => w1 p)
  change (K:ℚ)*(1-∏ p∈n.primeFactors\(S0∪R0), w p) ≤ 1
  rw [pack, prod_insert no2,prod_union dis]
  change (K:ℚ)*(1-w 2*(u*v)) ≤ 1
  have h : 1-w 2*(u*v) ≤ (1-w 2)+(1-u)+(1-v) := by
    have uv := mul_le_one₀ u1 v0 v1
    nlinarith [mul_nonneg (sub_nonneg.mpr (w1 2)) (sub_nonneg.mpr uv),
      mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr v1)]
  have mult := mul_le_mul_of_nonneg_left h kpos.le
  nlinarith

end Equipo2Glue

namespace Equipo2Compact
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

/-- For each bound on the size of the retained set, one accuracy is already
incompatible with unitary perfection provided the binary power is large. -/
theorem cutoff_obstruction (k : ℕ) : ∃ K : ℕ, 1 ≤ K ∧
    ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    ∀ P R S0 R0 : Finset ℕ,
    P = n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1) →
    R = n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1) →
    S0 ⊆ P → R0 ⊆ R → S0.card + R0.card ≤ k →
    8*K < padicValNat 2 n →
    (4*K:ℚ)*(1-∏ p∈P\S0, (p:ℚ)/(p+1:ℚ)) ≤ 1 →
    (∀ p∈R\R0, (8*K)^2 ≤ p^n.factorization p) → False := by
  obtain ⟨K,kp,gap⟩ := Equipo2Gap.tail_gap k
  refine ⟨K,kp,?_⟩
  intro n hn P R S0 R0 hp hr ss rs sz ha low small
  obtain ⟨sub,two,loss⟩ := Equipo2Glue.head_tail_glue hn hp hr ss rs ha low small
  let f := fun p : ℕ => p^n.factorization p
  have allw : (∏ p∈n.primeFactors, (f p:ℚ)/(f p+1)) = 1/2 := by
    have numerator := prod_primeFactors_pow_self hn.2.ne'
    have denominator : (∏ p∈n.primeFactors, ((f p:ℚ)+1)) = 2*(n:ℚ) := by
      exact_mod_cast (by simpa only [f,Nat.add_comm 1] using prod_eq_two_mul hn :
        (∏ p∈n.primeFactors, (f p+1))=2*n)
    rw [prod_div_distrib,denominator,← Nat.cast_prod]
    change (↑(∏ p∈n.primeFactors, p^n.factorization p):ℚ)/(2*n)=1/2
    rw [numerator]
    field_simp [show (n:ℚ)≠0 by exact_mod_cast hn.2.ne']
  have gt := gap n.primeFactors (S0∪R0) f sub ((card_union_le ..).trans sz) ⟨2,two⟩
    (fun p h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _) allw
  exact (not_lt_of_ge loss) (by simpa only [f,Nat.cast_pow] using gt)

/-- A finite-window budget for repeated components may disregard the small
simple targets charged to it. The size of its window is independent of n. -/
theorem finite_from_windows (F : ℕ → Prop) (perfect : ∀ n, F n → Erdos1052.IsUnitaryPerfect n)
    (simple : ∃ k : ℕ, ∀ n, F n →
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      (P.filter (fun p => p ≤ P.card)).card ≤ k)
    (repeated : ∃ l : ℕ, ∀ L : ℕ, ∃ A : ℕ, ∀ n, F n → A < padicValNat 2 n →
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
      (R.filter (fun r => r^n.factorization r<L^2)).card ≤
        l+5*(P.filter (fun p => p≤(L^2+1)^4+1)).card) :
    ∃ B : ℕ, ∀ n, F n → padicValNat 2 n ≤ B := by
  classical
  obtain ⟨k,hk⟩ := simple
  obtain ⟨l,hl⟩ := repeated
  obtain ⟨K,Kp,large⟩ := cutoff_obstruction (l+6*k)
  obtain ⟨N,tail⟩ := Equipo2SimpleTail.simple_tail (4*K) (by omega)
  let M := max N (((8*K)^2+1)^4+1)
  obtain ⟨J,_,few⟩ := cutoff_obstruction (l+6*M)
  obtain ⟨A,hA⟩ := hl (8*K)
  obtain ⟨B,hB⟩ := hl (8*J)
  refine ⟨8*K+8*J+A+B,?_⟩
  intro n hn
  by_contra! big
  let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
  let tiny := fun (L : ℕ) => R.filter (fun r => r^n.factorization r<L^2)
  have outside (L p : ℕ) (h : p∈R\tiny L) : L^2 ≤ p^n.factorization p := by
    obtain ⟨mem,not⟩ := mem_sdiff.mp h
    exact le_of_not_gt (fun lt => not (mem_filter.mpr ⟨mem,lt⟩))
  by_cases hm : M ≤ P.card
  · let S := P.filter (fun p => p≤P.card)
    have hs : S.card ≤ k := hk n hn
    have sub : P.filter (fun p => p≤((8*K)^2+1)^4+1) ⊆ S := by
      intro p hp
      obtain ⟨pP,sm⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨pP,sm.trans ((le_max_right ..).trans hm)⟩
    have cnt := hA n hn (by omega)
    change (tiny (8*K)).card ≤ l+5*(P.filter (fun p => p≤((8*K)^2+1)^4+1)).card at cnt
    have hcard := (card_le_card sub).trans hs
    have eq : P\S=P.filter (fun p => P.card<p) := by ext p; simp [S]; tauto
    apply large (perfect n hn) P R S (tiny (8*K)) rfl rfl (filter_subset ..) (filter_subset ..)
        (by omega) (by omega) _ (outside (8*K))
    rw [eq]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using tail P
      (fun p h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1) ((le_max_left ..).trans hm)
  · have cnt := hB n hn (by omega)
    change (tiny (8*J)).card ≤ l+5*(P.filter (fun p => p≤((8*J)^2+1)^4+1)).card at cnt
    have card := card_le_card (filter_subset (fun p => p≤((8*J)^2+1)^4+1) P)
    apply few (perfect n hn) P R P (tiny (8*J)) rfl rfl (Subset.rfl) (filter_subset ..)
        (by omega) (by omega) _ (outside (8*J))
    simp
end Equipo2Compact

/-! Counting one-step and two-step suppliers with bounded target valuations. -/
namespace Equipo2TwoHop
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem charge_cap {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T Q : Finset ℕ}
    (ht : T ⊆ n.primeFactors)
    (hq : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ n.factorization q ≤ B)
    (hdiv : ∀ r ∈ T, ∃ q ∈ Q, q ∣ 1+r^n.factorization r) : T.card ≤ B*Q.card := by
  classical
  choose g hm hd using hdiv
  let v (r : ℕ) := if h : r ∈ T then g r h else 0
  have map (r : ℕ) (h : r ∈ T) : v r ∈ Q := by simpa [v,h] using hm r h
  apply Finset.card_le_mul_card_image_of_maps_to map
  intro q hq'
  obtain ⟨pr,q2,cap⟩ := hq q hq'
  let F := T.filter (fun r => v r = q)
  have qdvd (r : ℕ) (h : r ∈ F) : q ∣ 1+r^n.factorization r := by
    obtain ⟨hr,eq⟩ := Finset.mem_filter.mp h
    simp only [v,dif_pos hr] at eq
    rw [←eq]
    exact hd r hr
  have divF : q^F.card ∣ ∏ r ∈ F, (1+r^n.factorization r) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ qdvd
  have divN : q^F.card ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact divF.trans (Finset.prod_dvd_prod_of_subset _ _ _ ((Finset.filter_subset _ _).trans ht))
  have h := (pr.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n ≠ 0)).mp divN
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_of_ne q2,zero_add] at h
  exact h.trans cap

theorem charge_two {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T Q P : Finset ℕ}
    (ht : T ⊆ n.primeFactors) (hq : Q ⊆ n.primeFactors)
    (qcap : ∀ q ∈ Q, q ≠ 2 ∧ n.factorization q ≤ B)
    (pcap : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1)
    (hdiv : ∀ r ∈ T, ∃ q ∈ Q, q ∣ 1+r^n.factorization r)
    (hop : ∀ q ∈ Q, ∃ p ∈ P, p ∣ 1+q^n.factorization q) : T.card ≤ B*P.card := by
  have t := charge_cap hn ht (fun q h => ⟨Nat.prime_of_mem_primeFactors (hq h),qcap q h⟩) hdiv
  have q := charge_cap (B:=1) hn hq (fun p h => ⟨(pcap p h).1,(pcap p h).2.1,(pcap p h).2.2.le⟩) hop
  simp only [one_mul] at q
  exact t.trans (Nat.mul_le_mul_left B q)

theorem charge_two_small {n L B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T P : Finset ℕ}
    (ht : T ⊆ n.primeFactors)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1)
    (paths : ∀ r ∈ T, r^n.factorization r ≤ L →
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ n.factorization q ≤ B ∧ q ∣ 1+r^n.factorization r ∧
        ∃ p ∈ P, p ∣ 1+q^n.factorization q) :
    (T.filter (fun r => r^n.factorization r ≤ L)).card ≤
      B*(P.filter (fun p => p ≤ (L+1)^B+1)).card := by
  classical
  let Q := n.primeFactors.filter (fun q =>
    q ≠ 2 ∧ n.factorization q ≤ B ∧ q ≤ L+1 ∧ ∃ p ∈ P, p ∣ 1+q^n.factorization q)
  apply charge_two (Q:=Q) hn ((Finset.filter_subset _ _).trans ht) (Finset.filter_subset _ _)
    (fun q h => ⟨(Finset.mem_filter.mp h).2.1,(Finset.mem_filter.mp h).2.2.1⟩)
    (fun p h => hp p (Finset.mem_filter.mp h).1)
  · intro r hr
    obtain ⟨hh,hl⟩ := Finset.mem_filter.mp hr
    obtain ⟨q,hq,h2,he,hd,hop⟩ := paths r hh hl
    have hle := Nat.le_of_dvd (by omega : 0 < 1+r^n.factorization r) hd
    exact ⟨q,Finset.mem_filter.mpr ⟨hq,h2,he,by omega,hop⟩,hd⟩
  · intro q h
    obtain ⟨_,_,he,hl,p,hp',hd⟩ := Finset.mem_filter.mp h
    have hle := Nat.le_of_dvd (by omega : 0 < 1+q^n.factorization q) hd
    have hpow := (Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right (by omega : 0 < L+1) he)
    exact ⟨p,Finset.mem_filter.mpr ⟨hp',by omega⟩,hd⟩

end Equipo2TwoHop

namespace Equipo2HeadCount
open Finset

theorem head_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (L : ℕ) {R P : Finset ℕ}
    (hr : R ⊆ n.primeFactors)
    (hp : ∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    let f := fun p : ℕ => p ^ n.factorization p
    let R0 := R.filter (fun r => f r < L^2)
    let T0 := R0.filter (fun r => ¬ (∃ p ∈ P, p ∣ 1+f r) ∧
      ¬ (∃ q ∈ n.primeFactors, q ≠ 2 ∧ n.factorization q ≤ 4 ∧ q ∣ 1+f r ∧ ∃ p ∈ P, p ∣ 1+f q))
    R0.card ≤ T0.card + 5*(P.filter (fun p => p ≤ (L^2+1)^4+1)).card := by
  classical
  intro f R0 T0
  let one (r : ℕ) := ∃ p ∈ P, p ∣ 1+f r
  let two (r : ℕ) := ∃ q ∈ n.primeFactors, q ≠ 2 ∧ n.factorization q ≤ 4 ∧ q ∣ 1+f r ∧ ∃ p ∈ P, p ∣ 1+f q
  let A := R0.filter one
  let B := R0.filter two
  let H := P.filter (fun p => p ≤ (L^2+1)^4+1)
  have subset : R0 ⊆ n.primeFactors := (filter_subset _ R).trans hr
  have lo {r} (h : r ∈ R0) : f r < L^2 := (mem_filter.mp h).2
  have widen : L^2 ≤ (L^2+1)^4+1 := by nlinarith [Nat.le_self_pow (by decide : 4 ≠ 0) (L^2+1)]
  have direct : A.card ≤ H.card := by
    rw [← Nat.one_mul H.card]
    apply Equipo2TwoHop.charge_cap (B:=1) hn ((filter_subset _ R0).trans subset)
    · intro p h
      obtain ⟨pm,p2,exp⟩ := hp p (mem_filter.mp h).1
      exact ⟨Nat.prime_of_mem_primeFactors pm,p2,exp.le⟩
    intro r h
    obtain ⟨rm, paths⟩ := mem_filter.mp h
    obtain ⟨p,pm,div⟩ := paths
    have pb := Nat.le_of_dvd (by omega : 0 < 1+f r) div
    exact ⟨p,mem_filter.mpr ⟨pm,(by have := lo rm; omega)⟩,div⟩
  have indirect : B.card ≤ 4*H.card := by
    have eq : B.filter (fun r => r^n.factorization r ≤ L^2) = B :=
      filter_eq_self.mpr fun r h => (lo (mem_filter.mp h).1).le
    have h := Equipo2TwoHop.charge_two_small (L:=L^2) (B:=4) (T:=B) (P:=P) hn
      ((filter_subset _ R0).trans subset)
      (fun p h => ⟨Nat.prime_of_mem_primeFactors (hp p h).1,(hp p h).2⟩)
      (fun r h _ => (mem_filter.mp h).2)
    simpa only [eq] using h
  have cover : R0 ⊆ (T0 ∪ A) ∪ B := by
    intro r h
    by_cases a : one r
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,a⟩))
    by_cases b : two r
    · exact mem_union_right _ (mem_filter.mpr ⟨h,b⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,a,b⟩))
  have c := (card_le_card cover).trans (card_union_le (T0 ∪ A) B)
  have u := card_union_le T0 A
  change R0.card ≤ T0.card + 5*H.card
  omega

end Equipo2HeadCount

/-! Concrete prime divisors and the fifty-prime support bound for the cross-supplier branch. -/

namespace CrossSupplierSupport

-- Lucas verifier from @AlfredMelson, merged PR #55551, based on MSE 4756846.
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

private theorem p2698649 : Nat.Prime 2698649 := by
  apply prime_of_cert 2698649 3 [2, 2, 2, 17, 19843] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals first  | norm_num

private theorem p818955883 : Nat.Prime 818955883 := by
  apply prime_of_cert 818955883 2 [2, 3, 3, 29, 457, 3433] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first  | norm_num

private theorem p1002402000793 : Nat.Prime 1002402000793 := by
  apply prime_of_cert 1002402000793 5 [2, 2, 2, 3, 3, 17, 818955883] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact p818955883 | norm_num

private theorem p151542184901 : Nat.Prime 151542184901 := by
  apply prime_of_cert 151542184901 2 [2, 2, 5, 5, 277, 677, 8081] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first  | norm_num

private theorem p4678410332263673 : Nat.Prime 4678410332263673 := by
  apply prime_of_cert 4678410332263673 3 [2, 2, 2, 17, 227, 151542184901] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact p151542184901 | norm_num

/-- Odd primes supplied by the 17-component when the large cross-divisibility holds. -/
theorem forced {e r : ℕ} (he : e % 11084 = 5542)
    (hr : r ∈ ({5, 29, 137, 653, 1361, 18257, 354689, 2698649, 4678410332263673} : Finset ℕ)) :
    Nat.Prime r ∧ r % 3 = 2 ∧ r ∣ 1 + 17 ^ e := by
  have h : r.Prime ∧ r % 3 = 2 ∧ r ∣ 17 ^ 5542 + 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h|h|h|h|h|h|h|h|h <;> subst r <;> refine ⟨by first | exact p2698649 | exact p4678410332263673 | norm_num, by decide, by decide +kernel⟩
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  let k := e / 11084
  have hE : e = 5542 * (2*k+1) := by dsimp [k]; omega
  have hOdd : Odd (2*k+1) := ⟨k, by omega⟩
  have hDiv := hOdd.nat_add_dvd_pow_add_pow (17 ^ 5542) 1
  simpa only [hE,pow_mul,one_pow,add_comm 1] using hDiv


private theorem numerator_lift {e r : ℕ} (he : e % 11084 = 5542) (hr : r ∣ 17^5542+1) :
    r ∣ 1+17^e := by
  let k := e / 11084
  have hE : e = 5542 * (2*k+1) := by dsimp [k]; omega
  have hOdd : Odd (2*k+1) := ⟨k, by omega⟩
  exact hr.trans (by simpa only [hE, pow_mul, one_pow, add_comm 1] using
    hOdd.nat_add_dvd_pow_add_pow (17^5542) 1)

private theorem successor {n p r : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (src : ∀ t ∈ n.primeFactors, 1+t^n.factorization t ∣ 2*n)
    (hr : r.Prime) (odd : r ≠ 2) (hd : r ∣ 1+p^n.factorization p) :
    r ∈ n.primeFactors := by
  have hh := hr.dvd_mul.mp (hd.trans (src p hp))
  exact Nat.mem_primeFactors.mpr ⟨hr, hh.resolve_left (fun h => odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)), hn⟩

private theorem repeated {n r : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (hr : r ∈ n.primeFactors)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hOdd : r ≠ 2)
    (hNotSimple : n.factorization r ≠ 1) : r ∈ S := by
  have rp := Nat.prime_of_mem_primeFactors hr
  have pos := rp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
  exact (hS r).mpr ⟨rp,hOdd,(rp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩

/-- Disjoint successor alternatives of three simple-or-repeated primes in the 17-component. -/
theorem cross_alternatives {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (h17 : 17 ∈ n.primeFactors) (he : n.factorization 17 % 11084 = 5542)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3=1)
    (src : ∀ t ∈ n.primeFactors, 1+t^n.factorization t ∣ 2*n) :
    (1002402000793 ∈ S ∨ 53 ∈ S) ∧ (8025469 ∈ S ∨ 173 ∈ S) ∧
    (2973121 ∈ S ∨ 1486561 ∈ S ∨ 11 ∈ S) := by
  have first {p : ℕ} (pr : p.Prime) (h2 : p ≠ 2) (hd : p ∣ 17^5542+1) :
      p ∈ n.primeFactors := successor hn h17 src pr h2 (numerator_lift he hd)
  have split {p r : ℕ} (hp : p ∈ n.primeFactors) (h2 : p ≠ 2)
      (rr : r.Prime) (r2 : r ≠ 2) (hd : r ∣ 1+p) : p ∈ S ∨ r ∈ n.primeFactors := by
    by_cases h : n.factorization p = 1
    · exact Or.inr (successor hn hp src rr r2 (by simpa [h] using hd))
    · exact Or.inl (repeated hn hp hS h2 h)
  have last {r : ℕ} (h : r ∈ n.primeFactors) (h2 : r ≠ 2) (h3 : r%3=2) : r ∈ S :=
    repeated hn h hS h2 (fun hs => by have := simple r h h2 hs; omega)
  constructor
  · have a := first p1002402000793 (by decide) (by decide +kernel)
    exact (split (r:=53) a (by decide) (by norm_num) (by decide) (by decide)).imp_right
      (fun h => last h (by decide) (by decide))
  constructor
  · have a := first (p:=8025469) (by norm_num) (by decide) (by decide +kernel)
    exact (split (r:=173) a (by decide) (by norm_num) (by decide) (by decide)).imp_right
      (fun h => last h (by decide) (by decide))
  · have a := first (p:=2973121) (by norm_num) (by decide) (by decide +kernel)
    apply (split (r:=1486561) a (by decide) (by norm_num) (by decide) (by decide)).imp_right
    intro h
    exact (split (r:=11) h (by decide) (by norm_num) (by decide) (by decide)).imp_right
      (fun h => last h (by decide) (by decide))




theorem fifty {S : Finset ℕ} (given : ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) ⊆ S)
    (alt : (1002402000793 ∈ S ∨ 53 ∈ S) ∧ (8025469 ∈ S ∨ 173 ∈ S) ∧
      (2973121 ∈ S ∨ 1486561 ∈ S ∨ 11 ∈ S))
    (U : Finset ℕ) (card : U.card=37) (hU : U ⊆ S) (res : ∀ r∈U, r%289=1) : 50 ≤ S.card := by
  classical
  obtain ⟨a,ha,haS⟩ : ∃ a ∈ ({1002402000793,53} : Finset ℕ), a ∈ S := by
    rcases alt.1 with h|h <;> exact ⟨_,by simp,h⟩
  obtain ⟨b,hb,hbS⟩ : ∃ b ∈ ({8025469,173} : Finset ℕ), b ∈ S := by
    rcases alt.2.1 with h|h <;> exact ⟨_,by simp,h⟩
  obtain ⟨c,hc,hcS⟩ : ∃ c ∈ ({2973121,1486561,11} : Finset ℕ), c ∈ S := by
    rcases alt.2.2 with h|h|h <;> exact ⟨_,by simp,h⟩
  let T := insert a (insert b (insert c ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ)))
  have cert : T.card=13 ∧ ∀ p ∈ T, p%289≠1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
      dsimp only [T] <;> decide +kernel
  have sub : T ⊆ S := Finset.insert_subset haS (Finset.insert_subset hbS (Finset.insert_subset hcS given))
  have dis : Disjoint T U := Finset.disjoint_left.mpr (fun {p} ht hu => cert.2 p ht (res p hu))
  have le := Finset.card_le_card (Finset.union_subset sub hU)
  rw [Finset.card_union_of_disjoint dis,cert.1,card] at le
  exact le


-- Odd-base primitive factors: @CataP97, merged PR #46854, extending #40529
-- and #46397. We use the stage divisibility only; @sobrien032's PR #52948
-- proves the stronger odd-valuation ranking. The rank-two cutoff is proved here.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem seed_ne_zero (x p j : ℕ) : (x ^ (p ^ j) + 1) ≠ 0 := Nat.succ_ne_zero _

private theorem seed_mod_three {x : ℕ} (hx : x % 3 = 1) (p j : ℕ) : (x ^ (p ^ j) + 1) % 3 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod, hx]
  simp

/-- The quotient of an odd power sum by its initial sum is odd. -/
private theorem quotient_odd_of_odd_power {u k d : ℕ} (hk : Odd k)
    (h : u^k+1 = (u+1)*d) : Odd d := by
  by_cases hu : Even u
  · have hOdd : Odd (u^k+1) := (hu.pow_of_ne_zero (Odd.pos hk).ne').add_one
    exact (Nat.odd_mul.mp (h ▸ hOdd)).2
  have huOdd := Nat.not_even_iff_odd.mp hu
  have huMod := Nat.odd_iff.mp huOdd
  have hPred : 2 ∣ u-1 := ⟨u/2,(Nat.two_mul_odd_div_two huMod).symm⟩
  have hSquareDvd : (u+1)*2 ∣ u^2-1 := by
    simpa only [← Nat.pow_two_sub_pow_two u 1,one_pow] using Nat.mul_dvd_mul_left (u+1) hPred
  have hSquare : u^2 ≡ 1 [MOD (u+1)*2] :=
    ((Nat.modEq_iff_dvd' (show 1 ≤ u^2 from Nat.pow_pos huOdd.pos)).mpr hSquareDvd).symm
  obtain ⟨j,rfl⟩ := hk
  have hPow : u^(2*j+1) ≡ u [MOD (u+1)*2] := by
    rw [pow_add,pow_mul,pow_one]
    simpa only [one_pow,one_mul] using (hSquare.pow j).mul_right u
  have hProduct : (u+1)*d ≡ (u+1)*1 [MOD (u+1)*2] := by
    simpa only [h,mul_one] using hPow.add_right 1
  exact Nat.odd_iff.mpr (Nat.ModEq.mul_left_cancel' (Nat.succ_ne_zero u) hProduct)

open Erdos1052SeedAmplification (seed_dvd_next)

private theorem prime_dvd_all_seeds {x p : ℕ} (hp : Odd p) (hx : p ∣ x + 1) :
    ∀ j, p ∣ (x ^ (p ^ j) + 1) := by
  intro j
  induction j with
  | zero => simpa using hx
  | succ j ih => exact ih.trans (seed_dvd_next hp j)

private theorem quotient_val
    {x p j d r : ℕ} (hp : Odd p) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrDvd : r ∣ (x ^ (p ^ j) + 1)) (hd : (x ^ (p ^ (j + 1)) + 1) = (x ^ (p ^ j) + 1) * d) (hd0 : d ≠ 0) :
    padicValNat r d = padicValNat r p := by
  let : Fact r.Prime := ⟨hr⟩
  have hrNot : ¬r ∣ x ^ (p ^ j) := fun h =>
    hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr (show r ∣ x ^ (p ^ j) + 1 from hrDvd))
  have hlte := padicValNat.pow_add_pow (x := x ^ (p ^ j)) (y := 1)
    (hr.odd_of_ne_two hr2) hrDvd hrNot hp
  simp only [one_pow, ← pow_mul, ← pow_succ] at hlte
  change padicValNat r ((x ^ (p ^ (j + 1)) + 1)) =
    padicValNat r ((x ^ (p ^ j) + 1)) + padicValNat r p at hlte
  rw [hd, padicValNat.mul (seed_ne_zero x p j) hd0] at hlte
  exact Nat.add_left_cancel hlte

private theorem primitive_order_dvd
    {x p j q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hnew : q ∣ (x ^ (p ^ (j + 1)) + 1)) (hold : ¬ q ∣ (x ^ (p ^ j) + 1)) :
    p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpodd := hp.odd_of_ne_two hp2
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hnew
  have hb : ¬ (((x ^ (p ^ j) + 1) : ℕ) : ZMod q) = 0 := fun h =>
    hold ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hf hb
  have hF : (-(x : ZMod q)) ^ p ^ (j + 1) = 1 := by
    rw [(hpodd.pow).neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hf)
  have hB : ¬ (-(x : ZMod q)) ^ p ^ j = 1 := by
    rw [(hpodd.pow).neg_pow]
    intro he
    exact hb (by rw [neg_eq_iff_eq_neg.mp he, neg_add_cancel])
  have hnz : -(x : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ hp.ne_zero)] at hF
    exact zero_ne_one hF
  have ho : orderOf (-(x : ZMod q)) = p ^ (j + 1) := orderOf_eq_prime_pow hB hF
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz

/-- Every exponent stage contributes a new prime congruent to 2 modulo 3.
The new prime also has a controlled multiplicative order. -/
private theorem primitive_prime
    {x p : ℕ} (hx3 : x % 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) (j : ℕ) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ (x ^ (p ^ (j + 1)) + 1) ∧
      ¬ q ∣ (x ^ (p ^ j) + 1) ∧ p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd := hp.odd_of_ne_two hp2
  obtain ⟨d, hd⟩ := seed_dvd_next (x := x) hpodd j
  have hd0 : d ≠ 0 := by
    intro h
    rw [h,mul_zero] at hd
    exact seed_ne_zero x p (j + 1) hd
  have hd3 : d % 3 = 1 := by
    have h := congrArg (fun n : ℕ => n % 3) hd
    rw [seed_mod_three hx3, Nat.mul_mod, seed_mod_three hx3] at h
    omega
  have hvd := quotient_val hpodd hp hp2 (prime_dvd_all_seeds hpodd hpx j) hd hd0
  rw [padicValNat_self] at hvd
  obtain ⟨k, hk⟩ := (dvd_iff_padicValNat_ne_zero hd0).mpr (by omega : padicValNat p d ≠ 0)
  have hk3 : k % 3 = 2 := by
    rw [hk, Nat.mul_mod, hp3] at hd3
    omega
  obtain ⟨q, hq, hqk, hq3⟩ := exists_prime_mod3 k hk3
  have hqd : q ∣ d := by rw [hk]; exact dvd_mul_of_dvd_right hqk p
  have hnew : q ∣ (x ^ (p ^ (j + 1)) + 1) := hd.symm ▸ dvd_mul_of_dvd_right hqd _
  have hPowerEq := hd
  rw [pow_succ p j,pow_mul] at hPowerEq
  have hdOdd : Odd d := quotient_odd_of_odd_power hpodd hPowerEq
  have hq2 : q ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hdOdd) (even_iff_two_dvd.mpr (h ▸ hqd))
  have hqne : q ≠ p := by
    intro he
    subst q
    have hpow : p ^ 2 ∣ d := by
      rw [hk, pow_two]
      exact Nat.mul_dvd_mul_left p hqk
    have := (padicValNat_dvd_iff_le hd0).mp hpow
    omega
  have hold : ¬ q ∣ (x ^ (p ^ j) + 1) := by
    intro hc
    let : Fact q.Prime := ⟨hq⟩
    have hval := quotient_val hpodd hq hq2 hc hd hd0
    have hval0 : padicValNat q d ≠ 0 := (dvd_iff_padicValNat_ne_zero hd0).mp hqd
    have hqp : q ∣ p := (dvd_iff_padicValNat_ne_zero hp.ne_zero).mpr (hval ▸ hval0)
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
  exact ⟨q, hq, hq2, hq3, hnew, hold, primitive_order_dvd hp hp2 hq hnew hold⟩


private theorem high_stages {x : ℕ} (hx : x%3=1) (seed : 17∣x+1) (j : ℕ) :
    ∃ U : Finset ℕ, U.card=j ∧ ∀ r∈U, r.Prime ∧ r≠2 ∧ r%3=2 ∧ r%289=1 ∧
      r∣x^(17^(j+1))+1 := by
  induction j with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨U,card,old⟩ := ih
    obtain ⟨r,pr,r2,r3,hd,fresh,rank⟩ := primitive_prime hx (by decide : Nat.Prime 17)
      (by decide) (by decide) seed (j+1)
    have outside : r∉U := fun h => fresh (old r h).2.2.2.2
    have low : (289:ℕ) ∣ 17^(j+1+1) := pow_dvd_pow 17 (by omega : 2≤j+1+1)
    have m := Nat.mod_eq_zero_of_dvd (low.trans rank)
    have pos := pr.pos
    refine ⟨insert r U, by rw [Finset.card_insert_of_notMem outside,card],?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨pr,r2,r3,by omega,hd⟩
    · obtain ⟨pt,t2,t3,tm,td⟩ := old t ht
      exact ⟨pt,t2,t3,tm,td.trans (seed_dvd_next (by decide : Odd (17:ℕ)) (j+1))⟩

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem odd_sum_dvd {m : ℕ} (h : Odd m) (x : ℕ) : x+1 ∣ x^m+1 := by
  simpa only [one_pow] using h.nat_add_dvd_pow_add_pow x 1

/-- The 17-component congruence and an exponent with a 38-fold 17-factor
force at least fifty distinct repeated odd primes of a three-free unitary perfect number. -/
theorem fifty_of_cross_supplier {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h3 : ¬3 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3=1)
    (h17 : 17 ∈ S) (he : n.factorization 17%11084=5542)
    (supply : ∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) :
    50 ≤ S.card := by
  have src (p : ℕ) (hp : p ∈ n.primeFactors) : 1+p^n.factorization p ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have prime17 : Nat.Prime 17 := by decide
  have h17n : 17 ∣ n := (dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans ((hS 17).mp h17).2.2
  have mem17 := Nat.mem_primeFactors.mpr ⟨prime17,h17n,hn.2.ne'⟩
  have from3 {r : ℕ} (hr : r ∈ n.primeFactors) (rr : r ≠ 2) (r3 : r%3=2) : r ∈ S :=
    repeated hn.2.ne' hr hS rr (fun hs => by have := simple r hr rr hs; omega)
  have known : ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) ⊆ S := by
    intro r hr
    by_cases H : r = 17
    · simpa [H] using h17
    have hh : r ∈ ({5,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) := by
      simpa [H] using hr
    obtain ⟨pr,r3,hd⟩ := forced he hh
    have r2 : r ≠ 2 := by
      intro h
      subst r
      exact (by decide : (2:ℕ) ∉ ({5,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ)) hh
    exact from3 (successor hn.2.ne' mem17 src pr r2 hd) r2 r3
  obtain ⟨q,hq,hd,hpow⟩ := supply
  obtain ⟨c,hc⟩ := hpow
  let x := q^c
  have power : x^(17^38) = q^n.factorization q := by
    rw [hc, Nat.mul_comm (17^38),pow_mul]
  have hd3 : ¬3 ∣ 1+q^n.factorization q := by
    intro yes
    exact h3 ((Nat.prime_three.dvd_mul.mp (yes.trans (src q hq))).resolve_left (by decide))
  have hx0 : x%3≠0 := by
    intro h
    have hq3 := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h : 3∣q^c)
    exact h3 (hq3.trans (Nat.dvd_of_mem_primeFactors hq))
  have hx2 : x%3≠2 := by
    intro h
    have h1 : 3∣x+1 := by omega
    have odd : Odd ((17:ℕ)^38) := (by decide : Odd (17:ℕ)).pow
    have dvd := odd_sum_dvd odd x
    rw [power] at dvd
    rw [add_comm 1] at hd3
    exact hd3 (h1.trans dvd)
  have hx3 : x%3=1 := by omega
  let : Fact (Nat.Prime 17) := ⟨prime17⟩
  have hseed : 17∣x+1 := by
    rw [←power] at hd
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.pow_card_pow] at z
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rwa [add_comm] at z
  obtain ⟨U,card,ranked⟩ := high_stages hx3 hseed 37
  apply fifty known (cross_alternatives hn.2.ne' mem17 he hS simple src) U card
  · intro r hr
    obtain ⟨pr,r2,r3,_,hdv⟩ := ranked r hr
    change r∣x^(17^38)+1 at hdv
    rw [power,add_comm (q^n.factorization q) 1] at hdv
    exact from3 (successor hn.2.ne' hq src pr r2 hdv) r2 r3
  · exact fun r hr => (ranked r hr).2.2.2.1

end CrossSupplierSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
open Finset

/-- The number of simple odd divisors up to the cardinality of their own set. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) → 50 ≤ S.card →
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    (P.filter (fun p => p≤P.card)).card ≤ k

/-- Count the repeated components missed by both types of short paths, for each fixed window. -/
def H2 : Prop :=
  ∃ l : ℕ, ∀ L : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) → 50 ≤ S.card → A < padicValNat 2 n →
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let f := fun p : ℕ => p^n.factorization p
    let R0 := R.filter (fun r => f r<L^2)
    (R0.filter (fun r => ¬(∃ p ∈ P, p ∣ 1+f r) ∧
      ¬(∃ q ∈ n.primeFactors, q≠2 ∧ n.factorization q≤4 ∧ q ∣ 1+f r ∧ ∃ p ∈ P, p ∣ 1+f q))).card ≤ l

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  classical
  intro u v
  obtain ⟨k,hk⟩ := u
  obtain ⟨l,hl⟩ := v
  let F := fun n : ℕ => Erdos1052.IsUnitaryPerfect n ∧ ∃ S : Finset ℕ,
    ((∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)) ∧
    (2 ≤ S.card) ∧
    (¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) ∧
    (¬ 3 ∣ n) ∧
    (padicValNat 2 n % 2 = 0) ∧
    (125 ≤ padicValNat 2 n) ∧
    ((∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)) ∧
    ((∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)) ∧
    ((∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1)) ∧
    (n.primeFactors.card % 2 = 1) ∧
    ((∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q)) ∧
    (padicValNat 2 n % 8 = 4) ∧
    (17 ∈ S) ∧
    (17 ∣ padicValNat 2 n) ∧
    (354689 ^ 2 ∣ n) ∧
    (padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card) ∧
    ((∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1)) ∧
    (¬354689 ∣ padicValNat 2 n) ∧
    (n.factorization 17 % 11084 = 5542) ∧
    (5 ∈ S) ∧
    (29 ∈ S) ∧
    ((∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q)) ∧ 50≤S.card
  obtain ⟨B,hB⟩ := Equipo2Compact.finite_from_windows F (fun _ h => h.1) (by
    refine ⟨k,?_⟩
    rintro n ⟨hn,S,hS,hcard,hproj,h3,he2,hmin,hsimp,heven,hseed,hpar,hsrc,h8,h17,h17a,hsquare,hrank,hlayers,hnot,hexp,h5,h29,hsup,fifty⟩
    exact hk n hn S hS hcard hproj h3 he2 hmin hsimp heven hseed hpar hsrc h8 h17 h17a hsquare hrank hlayers hnot hexp h5 h29 hsup fifty) (by
    refine ⟨l,?_⟩
    intro L
    obtain ⟨A,hA⟩ := hl L
    refine ⟨A,?_⟩
    rintro n ⟨hn,S,hS,hcard,hproj,h3,he2,hmin,hsimp,heven,hseed,hpar,hsrc,h8,h17,h17a,hsquare,hrank,hlayers,hnot,hexp,h5,h29,hsup,fifty⟩ ha
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    have ch := Equipo2HeadCount.head_count hn L (R:=R) (P:=P) (Finset.filter_subset ..)
      (fun _ h => Finset.mem_filter.mp h)
    exact ch.trans (Nat.add_le_add_right (hA n hn S hS hcard hproj h3 he2 hmin hsimp heven hseed hpar hsrc h8 h17 h17a hsquare hrank hlayers hnot hexp h5 h29 hsup fifty ha) _))
  refine ⟨B,?_⟩
  intro n hn S hS hcard hproj h3 he2 hmin hsimp heven hseed hpar hsrc h8 h17 h17a hsquare hrank hlayers hnot hexp h5 h29 hsup
  have fifty := CrossSupplierSupport.fifty_of_cross_supplier hn hS h3 hsimp h17 hexp hsup
  exact hB n ⟨hn,S,hS,hcard,hproj,h3,he2,hmin,hsimp,heven,hseed,hpar,hsrc,h8,h17,h17a,hsquare,hrank,hlayers,hnot,hexp,h5,h29,hsup,fifty⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
