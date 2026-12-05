import OMAStatements.S_oeis_a399381

/-!
# Common averages for the first squarefree multipliers

Aidan Markey posed the common-limit conjecture in OEIS A399381 and A399382.
This reduction proves the periodic reflection between the signs, the approximation
by finite prime tests, the semantics of the least positive multipliers, and the
passage to ordinary averages using completeness of the reals.

H1 asks for a short squarefree witness in each progression. It is a consequence of
Heath-Brown's least squarefree number theorem, applicable to arbitrary moduli.
H2 bounds the average number of long initial failures up to the same cutoff.
The written proof uses a divisor-square incidence count and Brun–Titchmarsh.
https://github.com/Mapika/open-math-agents/tree/78f1e96f9a9384b319057341fe886be71254de62/research/squarefree-multiplier-means

The block-counting proof of periodic Cesàro convergence adapts the elementary
division-with-remainder argument used in the Mapika MO 179372 project.
-/

namespace SquarefreeMeans
open Filter Finset
open scoped Topology

/-- A small prime square obstructs the indicated sign. -/
private def finiteFailure (plus : Bool) (Y k n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧
    (if plus then (k*n+1) ≡ 0 [MOD p^2] else (k*n) ≡ 1 [MOD p^2])

/-- Number of failed prefixes among lengths zero through A-1. The empty prefix
always contributes one when A is positive. -/
private noncomputable def cappedHit (plus : Bool) (A Y n : ℕ) : ℕ := by
  classical
  exact ∑ t ∈ range A, if ∀ k ∈ Icc 1 t, finiteFailure plus Y k n then 1 else 0

theorem cappedHit_le (plus : Bool) (A Y n : ℕ) : cappedHit plus A Y n ≤ A := by
  classical
  unfold cappedHit
  calc
    _ ≤ ∑ _ ∈ range A, 1 := by
      apply sum_le_sum; intro t _; split <;> omega
    _ = _ := by simp

private def modulus (Y : ℕ) : ℕ := ∏ p ∈ (range (Y+1)).filter Nat.Prime, p^2

private theorem modulus_pos (Y : ℕ) : 0 < modulus Y := by
  unfold modulus
  apply prod_pos
  intro p h
  exact pow_pos (mem_filter.mp h).2.pos _

private theorem modulus_dvd {p Y : ℕ} (hp : p.Prime) (hY : p ≤ Y) : p^2 ∣ modulus Y := by
  exact dvd_prod_of_mem (fun p : ℕ => p^2) (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)

private theorem cap_congr {s t : Bool} {A Y m n : ℕ}
    (h : ∀ k, finiteFailure s Y k m ↔ finiteFailure t Y k n) :
    cappedHit s A Y m = cappedHit t A Y n := by
  classical
  unfold cappedHit
  apply sum_congr rfl; intro t _
  simp_rw [h]
  split <;> simp_all

private theorem failure_shift (s : Bool) (Y k m q : ℕ) :
    finiteFailure s Y k (modulus Y*q+m) ↔ finiteFailure s Y k m := by
  have rule (p : ℕ) (hp : p.Prime) (hy : p ≤ Y) :
      ((if s then (k*(modulus Y*q+m)+1) ≡ 0 [MOD p^2] else (k*(modulus Y*q+m)) ≡ 1 [MOD p^2]) ↔
      (if s then (k*m+1) ≡ 0 [MOD p^2] else k*m ≡ 1 [MOD p^2])) := by
    have hz := (ZMod.natCast_eq_zero_iff (modulus Y) (p^2)).mpr (modulus_dvd hp hy)
    cases s <;> simp [← ZMod.natCast_eq_natCast_iff, hz]
  constructor <;> rintro ⟨p,hp,hy,h⟩
  · exact ⟨p,hp,hy,(rule p hp hy).mp h⟩
  · exact ⟨p,hp,hy,(rule p hp hy).mpr h⟩

private theorem failure_reflect {Y m n : ℕ} (hmn : m+n=modulus Y) (k : ℕ) :
    finiteFailure true Y k m ↔ finiteFailure false Y k n := by
  have rule (p : ℕ) (hp : p.Prime) (hy : p ≤ Y) :
      (k*m+1) ≡ 0 [MOD p^2] ↔ (k*n) ≡ 1 [MOD p^2] := by
    have hz : (↑(m+n) : ZMod (p^2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hmn ▸ modulus_dvd hp hy)
    push_cast at hz
    have hm : (m : ZMod (p^2)) = -(n : ZMod (p^2)) := eq_neg_of_add_eq_zero_left hz
    simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,hm,mul_neg]
    constructor <;> intro h <;> linear_combination -h
  constructor <;> rintro ⟨p,hp,hy,h⟩
  · exact ⟨p,hp,hy,(rule p hp hy).mp h⟩
  · exact ⟨p,hp,hy,(rule p hp hy).mpr h⟩

private theorem unshift {p : ℕ} (f : ℕ → ℕ) (h : f p = f 0) :
    (∑ i ∈ range p, (f (i+1) : ℝ)) = ∑ i ∈ range p, (f i : ℝ) := by
  have hh := (sum_range_succ' (fun i => (f i : ℝ)) p).symm.trans
    (sum_range_succ (fun i => (f i : ℝ)) p)
  rw [h] at hh
  exact add_right_cancel hh

private theorem icc_range (f : ℕ → ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (f n : ℝ)) = ∑ i ∈ range N, (f (i+1) : ℝ) := by
  rw [← Ico_succ_right_eq_Icc 1 N, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem periodic_average {p A : ℕ} (hp : 0<p) (f : ℕ → ℕ)
    (bound : ∀ i, f i ≤ A) (shift : ∀ q i, f (p*q+i) = f i) :
    Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (f i : ℝ))/n) atTop
      (𝓝 ((∑ i ∈ range p, (f i : ℝ))/p)) := by
  let S (n : ℕ) := ∑ i ∈ range n, (f (i+1) : ℝ)
  let v := ∑ i ∈ range p, (f i : ℝ)
  have period : S p = v := unshift _ (by simpa using shift 1 0)
  have add_blocks (q r : ℕ) : S (p*q+r) = S (p*q)+S r := by
    simp only [S,sum_range_add]; congr 1; apply sum_congr rfl; intro i _
    simp [Nat.add_assoc,shift]
  have blocks (q : ℕ) : S (p*q) = q * v := by
    induction q with
    | zero => simp [S]
    | succ q ih => rw [Nat.mul_succ,add_blocks,ih,period]; push_cast; ring
  have decomposition (n : ℕ) : S n = (n/p : ℕ)*v + S (n%p) := by
    calc
      S n = S (p*(n/p) + n%p) := congrArg S (by rw [Nat.add_comm, Nat.mod_add_div])
      _ = _ := by rw [add_blocks,blocks]
  have Sbound (n : ℕ) : S n ≤ (n : ℝ)*A := by
    calc
      S n ≤ ∑ _ ∈ range n, (A : ℝ) := by
        apply sum_le_sum; intro i _; exact_mod_cast bound (i+1)
      _ = _ := by simp
  have remLimit : Tendsto (fun n : ℕ => S (n%p)/n) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (.of_forall fun n => by dsimp [S]; positivity)
      (.of_forall fun n => (Sbound (n%p)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt n hp).le) (Nat.cast_nonneg A)))
      tendsto_natCast_atTop_atTop
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hp)).const_mul
    (v/p)
  have finalLim := lim.add remLimit
  simp only [sub_zero,mul_one,add_zero] at finalLim
  apply finalLim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [icc_range]
  change _ = S n/n
  rw [decomposition n]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have eqn : (n%p : ℕ) + (p:ℝ)*(n/p : ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n p
  field_simp
  linear_combination v*eqn.symm

theorem capped_common (A Y : ℕ) : ∃ c : ℝ, ∀ plus : Bool,
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (cappedHit plus A Y n : ℝ)) / (N : ℝ))
      atTop (𝓝 c) := by
  let p := modulus Y
  let f := fun b n => cappedHit b A Y n
  have shift (b : Bool) (q n : ℕ) : f b (p*q+n) = f b n :=
    cap_congr (fun k => failure_shift b Y k n q)
  have agree : (∑ i ∈ range p, (f true i : ℝ)) = ∑ i ∈ range p, (f false i : ℝ) := by
    rw [← unshift (f true) (by simpa using shift true 1 0)]
    calc
      _ = ∑ i ∈ range p, (f false (p-1-i) : ℝ) := by
        apply sum_congr rfl; intro i hi; congr 1
        apply cap_congr
        intro k
        exact failure_reflect (by change i+1+(p-1-i)=p; have := mem_range.mp hi; omega) k
      _ = _ := sum_range_reflect (fun i => (f false i : ℝ)) p
  refine ⟨(∑ i ∈ range p, (f false i : ℝ))/p, ?_⟩
  intro b
  have limit := periodic_average (modulus_pos Y) (f b) (cappedHit_le b A Y) (shift b)
  cases b
  · exact limit
  · rw [← agree]
    exact limit

end SquarefreeMeans


namespace SquarefreeMeans

open OMA.S_oeis_a399381

private noncomputable def Sterm (s : Bool) (n : ℕ) : ℕ :=
  if s then plusTerm n else minusTerm n

private def bad (s : Bool) (A Y n : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 A, ∃ p : ℕ, p.Prime ∧ Y < p ∧ p^2 ∣ (if s then k*n+1 else k*n-1)

private noncomputable instance (s : Bool) (A Y n : ℕ) : Decidable (bad s A Y n) := Classical.propDecidable _

private def sqValue (s : Bool) (n k : ℕ) : ℕ := if s then k*n+1 else k*n-1

private theorem exists_sq_value (s : Bool) {n : ℕ} (hn : 0<n) :
    ∃ k, 0<k ∧ Squarefree (sqValue s n k) := by
  cases s with
  | false =>
    obtain ⟨p,hp,hprime,h⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2
      (q := n) (a := -1) (by omega) isCoprime_one_left.neg_left
    have hz : (n : ℤ) ∣ (p : ℤ) + 1 := by simpa using h.symm.dvd
    have hd : n ∣ p+1 := by exact_mod_cast hz
    obtain ⟨k,hk⟩ := hd
    have hkpos : 0<k := by by_contra! he; simp_all
    refine ⟨k,hkpos,?_⟩
    have hval : sqValue false n k = p := by simp [sqValue, Nat.mul_comm, ← hk]
    rw [hval]
    exact hprime.prime.squarefree
  | true =>
    obtain ⟨p,hp,hprime,h⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2
      (q := n) (a := 1) (by omega) isCoprime_one_left
    have hz : (n : ℤ) ∣ (p : ℤ)-1 := h.symm.dvd
    have he : ((p-1 : ℕ) : ℤ) = (p:ℤ)-1 := by omega
    rw [← he] at hz
    obtain ⟨k,hk⟩ := Int.natCast_dvd_natCast.mp hz
    have hkpos : 0<k := by by_contra! h; simp_all; omega
    refine ⟨k,hkpos,?_⟩
    have hval : sqValue true n k = p := by simp [sqValue, Nat.mul_comm, ← hk]; omega
    rw [hval]
    exact hprime.prime.squarefree

private theorem sterm_eq (s : Bool) (n : ℕ) :
    Sterm s n = sInf {k : ℕ | 0<k ∧ Squarefree (sqValue s n k)} := by
  cases s <;> rfl

theorem sterm_spec (s : Bool) {n : ℕ} (hn : 0<n) :
    0<Sterm s n ∧ Squarefree (if s then Sterm s n*n+1 else Sterm s n*n-1) := by
  change 0<Sterm s n ∧ Squarefree (sqValue s n (Sterm s n))
  rw [sterm_eq]
  exact Nat.sInf_mem (exists_sq_value s hn)

private theorem sterm_le {s : Bool} {k n : ℕ} (hk : 0<k) (h : Squarefree (sqValue s n k)) :
    Sterm s n ≤ k := by
  rw [sterm_eq]
  exact Nat.sInf_le ⟨hk,h⟩

private theorem smallFailure_iff {s : Bool} {k n p : ℕ} (hk : 0<k) (hn : 0<n) :
    (if s then (k*n+1) ≡ 0 [MOD p^2] else (k*n) ≡ 1 [MOD p^2]) ↔
      p^2 ∣ sqValue s n k := by
  cases s
  · have h : 1 ≤ k*n := Nat.mul_pos hk hn
    exact Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' h)
  · exact Nat.modEq_zero_iff_dvd

private theorem prefix_lt {s : Bool} {Y n t : ℕ} (hn : 0<n)
    (h : ∀ k ∈ Finset.Icc 1 t, finiteFailure s Y k n) : t < Sterm s n := by
  by_contra! hs
  obtain ⟨hp,hq⟩ := sterm_spec s hn
  obtain ⟨p,pr,_,he⟩ := h _ (Finset.mem_Icc.mpr ⟨hp,hs⟩)
  apply Nat.squarefree_iff_prime_squarefree.mp hq p pr
  simpa only [sqValue,pow_two] using (smallFailure_iff hp hn).mp he

private theorem prefix_of_lt {s : Bool} {A Y n t : ℕ} (hn : 0<n)
    (ht : t ≤ A) (hbad : ¬bad s A Y n) (hh : t<Sterm s n) :
    ∀ k ∈ Finset.Icc 1 t, finiteFailure s Y k n := by
  intro k hk
  obtain ⟨hk1,hkt⟩ := Finset.mem_Icc.mp hk
  have hsq : ¬Squarefree (sqValue s n k) := fun hs => by
    have h := sterm_le hk1 hs
    omega
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p,hp,hd⟩ := hsq
  have hd' : p^2 ∣ sqValue s n k := by simpa [pow_two] using hd
  refine ⟨p,hp,?_,(smallFailure_iff hk1 hn).mpr hd'⟩
  by_contra! hy
  exact hbad ⟨k,Finset.mem_Icc.mpr ⟨hk1,by omega⟩,p,hp,hy,hd'⟩

private theorem count_prefixes (A m : ℕ) :
    (∑ t ∈ Finset.range A, if t < m then 1 else 0) = min A m := by
  classical
  have he : (Finset.range A).filter (fun t => t < m) = Finset.range (min A m) := by
    ext t
    simp
  rw [← Finset.sum_filter]
  simp [he]

theorem cap_le_term (s : Bool) (A Y n : ℕ) (hn : 0<n) :
    cappedHit s A Y n ≤ Sterm s n := by
  classical
  apply le_trans (b := min A (Sterm s n)) _ (min_le_right _ _)
  rw [← count_prefixes]
  unfold cappedHit
  apply Finset.sum_le_sum
  intro t _
  split_ifs with h h' h' <;> first | omega | exact (h' (prefix_lt hn h)).elim

theorem gap_le (s : Bool) (A Y n : ℕ) (hn : 0<n) :
    Sterm s n - cappedHit s A Y n ≤ (Sterm s n - A) + (if bad s A Y n then A else 0) := by
  classical
  by_cases hb : bad s A Y n
  · rw [if_pos hb]; omega
  rw [if_neg hb,Nat.add_zero]
  have eq : cappedHit s A Y n = min A (Sterm s n) := by
    rw [← count_prefixes]
    unfold cappedHit
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hh : t < Sterm s n
    · rw [if_pos (prefix_of_lt hn (Finset.mem_range.mp ht).le hb hh),if_pos hh]
    · rw [if_neg (fun h => hh (prefix_lt hn h)),if_neg hh]
  omega

end SquarefreeMeans


namespace SquarefreeMeans
open Filter Finset
open scoped Topology

theorem common_of_approximation {f : Bool → ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ s, ∀ᶠ N in atTop, |f s N - c| < ε) :
    ∃ c : ℝ, ∀ s, Tendsto (f s) atTop (𝓝 c) := by
  have hc : CauchySeq (f false) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨c, hclose⟩ := h (ε/2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hclose false)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hx := abs_sub_lt_iff.mp (hN m hm)
    have hy := abs_sub_lt_iff.mp (hN n hn)
    exact abs_sub_lt_iff.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  obtain ⟨c, hlim⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, fun s => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨b, hb⟩ := h (ε/3) (by positivity)
  filter_upwards [hb s, hb false, Metric.tendsto_nhds.mp hlim (ε/3) (by positivity)] with N h₁ h₂ h₃
  rw [Real.dist_eq] at h₃ ⊢
  rcases abs_sub_lt_iff.mp h₁ with ⟨h₄,h₅⟩
  rcases abs_sub_lt_iff.mp h₂ with ⟨h₆,h₇⟩
  rcases abs_sub_lt_iff.mp h₃ with ⟨h₈,h₉⟩
  exact abs_sub_lt_iff.mpr ⟨by linarith,by linarith⟩

private noncomputable def mean (v : ℕ → ℕ) (N : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 N, (v n : ℝ)) / (N : ℝ)

theorem mean_bounds {v w t e : ℕ → ℕ} {A N : ℕ}
    (hle : ∀ n, 0 < n → w n ≤ v n)
    (hgap : ∀ n, 0 < n → v n - w n ≤ t n + A * e n) :
    |mean v N - mean w N| ≤ mean t N + A * mean e N := by
  have h₁ : (∑ n ∈ Icc 1 N, (w n : ℝ)) ≤ ∑ n ∈ Icc 1 N, (v n : ℝ) := by
    apply sum_le_sum
    intro n hn
    exact_mod_cast hle n (mem_Icc.mp hn).1
  have h₂ : (∑ n ∈ Icc 1 N, ((v n : ℝ) - (w n : ℝ))) ≤
      ∑ n ∈ Icc 1 N, ((t n : ℝ) + (A : ℝ) * (e n : ℝ)) := by
    apply sum_le_sum
    intro n hn
    have hx := Nat.sub_le_iff_le_add.mp (hgap n (mem_Icc.mp hn).1)
    have hy : (v n : ℝ) ≤ (t n : ℝ)+(A : ℝ)*(e n : ℝ)+(w n : ℝ) := by exact_mod_cast hx
    linarith
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h₂
  unfold mean
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) (by positivity))]
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h₂ (by positivity)
end SquarefreeMeans


/-! Upper density of large-prime-square failures for a fixed number of tested
multipliers in OEIS A399381 and A399382. Removing the single index n=1 makes
every tested integer positive. For each multiplier k and each divisor square
d², the positive quotients (kn±1)/d² identify distinct indices. -/
namespace SquarefreeMeans
open Finset
private def sqArg (s : Bool) (k n : ℕ) : ℕ := if s then k*n+1 else k*n-1
private def incidenceCell (s : Bool) (k d N : ℕ) :=
  (Icc 2 N).filter fun n => d^2 ∣ sqArg s k n

private theorem arg_pos {k n : ℕ} (s : Bool) (hk : 1≤k) (hn : 2≤n) : 0 < sqArg s k n := by
  have H := Nat.mul_le_mul hk hn
  cases s <;> simp only [sqArg,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem arg_le {k n A N : ℕ} (s : Bool) (hk : k≤A) (hn : n≤N) :
    sqArg s k n ≤ A*N+1 := by
  have H := Nat.mul_le_mul hk hn
  cases s <;> simp only [sqArg,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem cell_card (s : Bool) {k d A N : ℕ} (hk : k ∈ Icc 1 A) :
    (incidenceCell s k d N).card ≤ (A*N+1)/d^2 := by
  have hkp := (mem_Icc.mp hk).1
  have target := card_le_card_of_injOn (s:=incidenceCell s k d N) (t:=Icc 1 ((A*N+1)/d^2))
    (fun n => sqArg s k n / d^2)
  rw [Nat.card_Icc] at target
  simpa only [Nat.add_sub_cancel] using target (by
    intro n hn
    obtain ⟨hm,hd⟩ := mem_filter.mp hn
    have hp := arg_pos s hkp (mem_Icc.mp hm).1
    have he := Nat.div_mul_cancel hd
    apply mem_Icc.mpr
    exact ⟨by
      change 0 < sqArg s k n / d^2
      apply Nat.pos_of_ne_zero
      intro hzero
      rw [hzero,zero_mul] at he
      exact (Nat.ne_of_gt hp) he.symm,
      Nat.div_le_div_right (arg_le s (mem_Icc.mp hk).2 (mem_Icc.mp hm).2)⟩) (by
    intro n hn m hm he
    have hn' := mem_filter.mp hn
    have hm' := mem_filter.mp hm
    have harg : sqArg s k n = sqArg s k m := by
      calc sqArg s k n = sqArg s k n / d^2 * d^2 := (Nat.div_mul_cancel hn'.2).symm
           _ = sqArg s k m / d^2 * d^2 := congrArg (· * d^2) he
           _ = sqArg s k m := Nat.div_mul_cancel hm'.2
    have hpn := Nat.mul_le_mul hkp (mem_Icc.mp hn'.1).1
    have hpm := Nat.mul_le_mul hkp (mem_Icc.mp hm'.1).1
    have hmul : k*n=k*m := by
      cases s <;> simp only [sqArg,Bool.false_eq_true,ite_false,ite_true] at harg <;> omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul)

private theorem tail_sum (Y r : ℕ) (hY : 0<Y) :
    (∑ i ∈ range r, 1 / ((Y:ℝ)+i+1)^2) ≤ 1/(Y:ℝ) - 1/((Y:ℝ)+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    push_cast
    have h : 0 < (Y:ℝ)+r := by positivity
    have h' : 0 < (Y:ℝ)+r+1 := by positivity
    have hrec : 1/((Y:ℝ)+r+1)^2 ≤ 1/((Y:ℝ)+r) - 1/((Y:ℝ)+r+1) := by
      field_simp
      nlinarith
    have hsame : (Y:ℝ)+(r+1)=Y+r+1 := by ring
    rw [hsame]
    linarith

open Classical in
private theorem count_bad (s : Bool) (A Y N : ℕ) :
    ((Icc 1 N).filter (bad s A Y)).card ≤
      A * ∑ i ∈ range (A*N+1), (A*N+1)/(Y+i+1)^2 + 1 := by
  classical
  let L := A*N+1
  let cells (k : ℕ) := (range L).biUnion fun i => incidenceCell s k (Y+i+1) N
  let all := (Icc 1 A).biUnion cells
  have cover : (Icc 1 N).filter (bad s A Y) ⊆ insert 1 all := by
    intro n hn
    obtain ⟨hn, k, hk, d, hd, hy, hv⟩ := mem_filter.mp hn
    by_cases h1 : n=1
    · simp [h1]
    · apply mem_insert_of_mem
      apply mem_biUnion.mpr
      refine ⟨k,hk,mem_biUnion.mpr ?_⟩
      have hn' := mem_Icc.mp hn
      have hk' := mem_Icc.mp hk
      change d^2 ∣ sqArg s k n at hv
      have hd2 := Nat.le_of_dvd (arg_pos s hk'.1 (by omega : 2 ≤ n)) hv
      have hd1 : d ≤ d^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right d hd.pos
      have hL := arg_le s hk'.2 hn'.2
      refine ⟨d-Y-1,mem_range.mpr (by dsimp [L]; omega),?_⟩
      rw [show Y+(d-Y-1)+1=d by omega]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hn'.2⟩,hv⟩
  have cellLim (k : ℕ) (hk : k ∈ Icc 1 A) : (cells k).card ≤ ∑ i ∈ range L, L/(Y+i+1)^2 :=
    card_biUnion_le.trans (sum_le_sum fun i _ => cell_card s hk)
  have hall : all.card ≤ A * ∑ i ∈ range L, L/(Y+i+1)^2 := by
    calc
      _ ≤ ∑ k ∈ Icc 1 A, (cells k).card := card_biUnion_le
      _ ≤ ∑ _ ∈ Icc 1 A, ∑ i ∈ range L, L/(Y+i+1)^2 := sum_le_sum cellLim
      _ = _ := by simp [Nat.card_Icc]
  exact (card_le_card cover).trans ((card_insert_le _ _).trans (Nat.add_le_add_right hall 1))

open Filter
open scoped Topology
open Classical in
/-- A finite uniform bound for either sign and every 1 ≤ Y ≤ N. -/
theorem incidence_bound (s : Bool) (A : ℕ) {Y N : ℕ} (hY : 0<Y) (hN : Y≤N) :
    mean (fun n => if bad s A Y n then 1 else 0) N ≤ (1 + (A:ℝ)*(A+1))/Y := by
  classical
  let L := A*N+1
  have hsum : (∑ i ∈ range L, ((L/(Y+i+1)^2 : ℕ):ℝ)) ≤ (L:ℝ)/Y := by
    calc
      _ ≤ ∑ i ∈ range L, (L:ℝ)*(1/((Y:ℝ)+i+1)^2) := by
        apply sum_le_sum; intro i _
        have he := Nat.cast_div_le (α:=ℝ) (m:=L) (n:=(Y+i+1)^2)
        push_cast at he
        simpa only [div_eq_mul_inv,one_mul] using he
      _ = (L:ℝ) * ∑ i ∈ range L, 1/((Y:ℝ)+i+1)^2 := (mul_sum ..).symm
      _ ≤ (L:ℝ) * (1/Y - 1/((Y:ℝ)+L)) :=
        mul_le_mul_of_nonneg_left (tail_sum Y L hY) (by positivity)
      _ ≤ _ := by
        rw [mul_sub,mul_one_div]
        apply sub_le_self
        positivity
  have hc : (((Icc 1 N).filter (bad s A Y)).card:ℝ) ≤
      (A:ℝ) * (∑ i ∈ range L, ((L/(Y+i+1)^2 : ℕ):ℝ)) + 1 := by
    exact_mod_cast count_bad s A Y N
  have hc' := hc.trans (add_le_add (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg A)) (le_refl (1:ℝ)))
  unfold mean
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_boole]
  have hn : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le hY hN)
  have hy : 0 < (Y:ℝ) := by exact_mod_cast hY
  apply (div_le_div_iff₀ hn hy).mpr
  have hh : (((Icc 1 N).filter (bad s A Y)).card:ℝ) * Y ≤ (A:ℝ)*L+Y := by
    have := mul_le_mul_of_nonneg_right hc' hy.le
    field_simp [ne_of_gt hy] at this ⊢
    linarith
  dsimp [L] at hh
  push_cast at hh
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hYN : (Y:ℝ)≤N := by exact_mod_cast hN
  have hh' := mul_le_mul_of_nonneg_left hN1 (Nat.cast_nonneg A)
  nlinarith only [hh,hh',hYN]

open Classical in
/-- At fixed prefix length, the density of failures from omitted primes is arbitrarily small. -/
theorem incidence_small (A : ℕ) (ε : ℝ) (hε : 0<ε) : ∃ Y : ℕ, ∀ s : Bool,
    ∀ᶠ N in atTop, mean (fun n => if bad s A Y n then 1 else 0) N < ε := by
  obtain ⟨Y,hY⟩ := exists_nat_gt ((1+(A:ℝ)*(A+1))/ε)
  have hYp : 0<(Y:ℝ) := lt_trans (by positivity) hY
  have hb := (div_lt_iff₀ hε).mp hY
  refine ⟨Y, fun s => ?_⟩
  filter_upwards [eventually_ge_atTop Y] with N hN
  apply lt_of_le_of_lt (incidence_bound s A (Nat.cast_pos.mp hYp) hN)
  exact (div_lt_iff₀ hYp).mpr (by linarith)

end SquarefreeMeans


namespace OMA.R_oeis_a399381_R1
open SquarefreeMeans Filter Finset
open scoped Topology Classical
open OMA.S_oeis_a399381

private theorem no_value {s : Bool} {n t : ℕ} (hn : 0<n) :
    (∀ k ∈ Finset.Icc 1 t, ¬ Squarefree (if s then k*n+1 else k*n-1)) ↔ t < Sterm s n := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨hp, hs⟩ := sterm_spec s hn
    exact h _ (mem_Icc.mpr ⟨hp,he⟩) hs
  · intro h k hk hs
    have hl : Sterm s n ≤ k := by
      cases s with
      | false => exact Nat.sInf_le (s := {i : ℕ | 0 < i ∧ Squarefree (i*n-1)}) ⟨(mem_Icc.mp hk).1, hs⟩
      | true => exact Nat.sInf_le (s := {i : ℕ | 0 < i ∧ Squarefree (i*n+1)}) ⟨(mem_Icc.mp hk).1, hs⟩
    exact (not_lt_of_ge hl) ((mem_Icc.mp hk).2.trans_lt h)

/-- Existence of a squarefree value in each progression within the pointwise cutoff. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 1 N, ∀ s : Bool,
    ∃ k ∈ Finset.Icc 1 (Nat.nthRoot 50 (N^23)),
      Squarefree (if s then k*n+1 else k*n-1)

/-- Averaged long runs of squarefree failures, tested only up to the cutoff. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ s : Bool, ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Finset.Icc 1 N,
      (((Finset.Ico A (Nat.nthRoot 50 (N^23))).filter fun t =>
        ∀ k ∈ Finset.Icc 1 t, ¬ Squarefree (if s then k*n+1 else k*n-1)).card : ℝ)) /
      (N : ℝ) < ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399381.main := by
  classical
  intro h₁ h₂
  have hui (δ : ℝ) (hδ : 0<δ) : ∃ A : ℕ, ∀ s : Bool,
      ∀ᶠ N : ℕ in atTop, mean (fun n => Sterm s n - A) N < δ := by
    obtain ⟨A, hA⟩ := h₂ δ hδ
    refine ⟨A, fun s => ?_⟩
    filter_upwards [h₁, hA s] with N hw hb
    convert hb using 1
    unfold mean
    congr 1
    apply sum_congr rfl
    intro n hn
    have hpos : 0 < n := (mem_Icc.mp hn).1
    obtain ⟨k,hk,hsk⟩ := hw n hn s
    have hcut : Sterm s n ≤ Nat.nthRoot 50 (N^23) := by
      by_contra! h
      exact (no_value hpos).mpr h k hk hsk
    have he : ((Ico A (Nat.nthRoot 50 (N^23))).filter fun t =>
        ∀ i ∈ Icc 1 t, ¬Squarefree (if s then i*n+1 else i*n-1)) = Ico A (Sterm s n) := by
      ext t
      simp only [mem_filter,mem_Ico,no_value hpos]
      omega
    rw [he, Nat.card_Ico]
  have close : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ s : Bool, ∀ᶠ N : ℕ in atTop,
      |mean (Sterm s) N - c| < ε := by
    intro ε hε
    obtain ⟨A, hA⟩ := hui (ε/3) (by positivity)
    obtain ⟨Y, hY⟩ := incidence_small A ((ε/3)/((A:ℝ)+1)) (by positivity)
    obtain ⟨c, hc⟩ := capped_common A Y
    refine ⟨c, fun s => ?_⟩
    let event : ℕ → ℕ := fun n => if bad s A Y n then 1 else 0
    have inc : ∀ᶠ N : ℕ in atTop, mean event N < (ε/3)/((A:ℝ)+1) := hY s
    have tail : ∀ᶠ N : ℕ in atTop, mean (fun n => Sterm s n - A) N < ε/3 := hA s
    have per : Tendsto (mean (cappedHit s A Y)) atTop (𝓝 c) := hc s
    filter_upwards [inc, tail, Metric.tendsto_nhds.mp per (ε/3) (by positivity)] with N hi ht hp
    rw [Real.dist_eq] at hp
    have gap (n : ℕ) (hn : 0<n) : Sterm s n - cappedHit s A Y n ≤
        (Sterm s n - A) + A * event n := by
      simpa [event, mul_ite] using gap_le s A Y n hn
    have hb := mean_bounds (N := N) (fun n hn => cap_le_term s A Y n hn) gap
    have pos : (0:ℝ) ≤ mean event N := by unfold mean; positivity
    have hscale := (lt_div_iff₀ (by positivity : 0 < (A:ℝ)+1)).mp hi
    have tr := abs_sub_le (mean (Sterm s) N) (mean (cappedHit s A Y) N) c
    nlinarith
  obtain ⟨c,hc⟩ := common_of_approximation close
  exact ⟨c, hc false, hc true⟩

end OMA.R_oeis_a399381_R1
