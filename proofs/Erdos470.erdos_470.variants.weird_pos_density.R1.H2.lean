import OMAReductions.R_Erdos470_erdos_470_variants_weird_pos_density_R1
import Mathlib.NumberTheory.Chebyshev


/-!
The pseudoperfect numbers have a natural density (Davenport 1933 / Erdos 1934 / Benkoski-Erdos 1974).

A q66 with no prime divisors separates a q65 part of the integer from its
remaining factors. When the q65 part is small enough and the reciprocal
sum of the remaining divisors is small, weirdness is decided by the q65
part. The reciprocal divisor criterion follows Benkoski and Erdős, *On Weird
and Pseudoperfect Numbers* (1974). The Chinese remainder theorem gives a
uniform chance of finding such
a q66. Iterating this estimate yields arbitrarily accurate periodic
approximations and hence a natural density.

For positivity, restrict to multiples of 70 whose multiplier has no
small prime factor. The reciprocal tail exceeds the stability threshold
for too few multipliers to account for the whole restriction.
-/

open Finset Filter
open scoped Topology

namespace PseudoperfectDensity

private theorem q26 {c m : ℕ} (hc : 0 < c) :
    ((c*m).properDivisors.filter (fun d => c ∣ d)) =
      m.properDivisors.image (fun d => c*d) := by
  ext d
  constructor
  · intro hd
    obtain ⟨hd, e, rfl⟩ := mem_filter.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨a, ha⟩ := hdiv
    refine mem_image.mpr ⟨e, Nat.mem_properDivisors.mpr ⟨⟨a, ?_⟩,
      Nat.lt_of_mul_lt_mul_left hlt⟩, rfl⟩
    apply Nat.eq_of_mul_eq_mul_left hc
    simpa only [mul_assoc] using ha
  · intro hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp he
    obtain ⟨a, rfl⟩ := hdiv
    exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨⟨a, by ring⟩,
      Nat.mul_lt_mul_of_pos_left hlt hc⟩, dvd_mul_right _ _⟩

private theorem q14 {c m : ℕ} (hc : 0 < c) {S : Finset ℕ}
    (hS : S ⊆ (c*m).properDivisors) :
    (∑ d ∈ S, d) =
      c * (∑ d ∈ m.properDivisors.filter (fun d => c*d ∈ S), d) +
        ∑ d ∈ S.filter (fun d => ¬ c ∣ d), d := by
  classical
  let R := m.properDivisors.filter (fun d => c*d ∈ S)
  have h : S.filter (fun d => c ∣ d) = R.image (fun d => c*d) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hs, hcd⟩ := mem_filter.mp hd
      have hd := mem_filter.mpr ⟨hS hs, hcd⟩
      rw [q26 hc] at hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hs⟩, rfl⟩
    · intro hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2, dvd_mul_right _ _⟩
  have hi : (R : Set ℕ).InjOn (fun d => c*d) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hc h
  rw [← sum_filter_add_sum_filter_not S (fun d => c ∣ d), h, sum_image hi, ← mul_sum]


private theorem q5 {c m : ℕ} (hc : 0 < c) (hm : 0 < m)
    (hsmall : (∑ d ∈ (c*m).properDivisors.filter (fun d => ¬ c ∣ d), d) < c) :
    (c*m).Pseudoperfect ↔ m.Pseudoperfect := by
  classical
  have hi : Function.Injective (fun d => c*d) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hc h
  have hp : (c*m).Pseudoperfect ↔ m.Pseudoperfect := by
    constructor
    · rintro ⟨_, S, hS, hsum⟩
      let T := m.properDivisors.filter (fun d => c*d ∈ S)
      let r := ∑ d ∈ S.filter (fun d => ¬c ∣ d), d
      have he : c * (∑ d ∈ T, d) + r = c*m := (q14 hc hS).symm.trans hsum
      have hd : c ∣ (c * (∑ d ∈ T, d) + r) := by rw [he]; exact dvd_mul_right _ _
      have hrd : c ∣ r := by
        simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hd (dvd_mul_right c (∑ d ∈ T, d))
      have hrc : r < c := by
        apply lt_of_le_of_lt _ hsmall
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS) (fun _ _ _ => Nat.zero_le _)
      have hr0 : r = 0 := by
        by_contra h
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hrd).not_gt hrc
      rw [hr0, add_zero] at he
      exact ⟨hm, T, filter_subset _ _, Nat.eq_of_mul_eq_mul_left hc he⟩
    · rintro ⟨_, T, hT, ht⟩
      refine ⟨mul_pos hc hm, T.image (fun d => c*d), ?_, ?_⟩
      · intro d hd
        have hd' : d ∈ m.properDivisors.image (fun d => c*d) := image_subset_image hT hd
        rw [← q26 hc] at hd'
        exact (mem_filter.mp hd').1
      · rw [sum_image hi.injOn, ← mul_sum, ht]
  exact hp

private noncomputable def q18 (n Y : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => Y < d), 1/(d : ℝ)

private theorem q1 {c m Y : ℕ} (hc : 0 < c) (hm : 0 < m)
    (hcut : ∀ d, d ∣ c*m → d ≤ Y → d ∣ m)
    (ht : q18 (c*m) Y < 1/(m : ℝ)) :
    (c*m).Pseudoperfect ↔ m.Pseudoperfect := by
  let n := c*m
  let A := n.properDivisors.filter (fun d => ¬ c ∣ d)
  have hn : 0 < n := mul_pos hc hm
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd (d : ℕ) (hd : d ∈ A) : d ∣ n ∧ 0 < d ∧ ¬ c ∣ d := by
    obtain ⟨hd₁, hd₂⟩ := mem_filter.mp hd
    have hdd := (Nat.mem_properDivisors.mp hd₁).1
    exact ⟨hdd, Nat.pos_of_dvd_of_pos hdd hn, hd₂⟩
  let f (d : ℕ) := n/d
  have hf (d : ℕ) (h : d ∈ A) : n = d * f d := by
    exact (Nat.mul_div_cancel' (hd d h).1).symm
  have hfd (d : ℕ) (h : d ∈ A) : f d ∣ n := ⟨d, by rw [hf d h, mul_comm]⟩
  have hpos (d : ℕ) (h : d ∈ A) : 0 < f d := Nat.pos_of_dvd_of_pos (hfd d h) hn
  have hinj : (A : Set ℕ).InjOn f := by
    intro a ha b hb he
    apply Nat.eq_of_mul_eq_mul_right (hpos b hb)
    rw [← he, ← hf a ha, he, ← hf b hb]
  have hsub : A.image f ⊆ n.divisors.filter (fun d => Y < d) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfd b hb, hn.ne'⟩, ?_⟩
    by_contra! hY
    obtain ⟨e, he⟩ := hcut (f b) (hfd b hb) hY
    apply (hd b hb).2.2
    refine ⟨e, Nat.eq_of_mul_eq_mul_right (hpos b hb) ?_⟩
    calc
      b * f b = n := (hf b hb).symm
      _ = c * (f b * e) := congrArg (c * ·) he
      _ = (c * e) * f b := by ring
  have hsum : ((∑ d ∈ A, d : ℕ) : ℝ) / n ≤ q18 n Y := by
    rw [Nat.cast_sum, sum_div]
    calc
      _ = ∑ d ∈ A, (1 : ℝ)/(f d : ℝ) := by
        apply sum_congr rfl
        intro d hda
        have hf' : (n : ℝ) = d * (f d : ℝ) := by exact_mod_cast hf d hda
        rw [hf']
        have hdp : (d : ℝ) ≠ 0 := by exact_mod_cast (hd d hda).2.1.ne'
        field_simp
      _ = ∑ e ∈ A.image f, (1 : ℝ)/(e : ℝ) := (sum_image (f := fun e : ℕ => (1 : ℝ)/(e : ℝ)) hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  apply q5 hc hm
  have hh := hsum.trans_lt ht
  have he : (1 : ℝ)/(m : ℝ) * n = (c : ℝ) := by
    dsimp [n]
    push_cast
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [div_lt_iff₀ hnr, he] at hh
  exact_mod_cast hh

private def q62 (m : ℕ) (f : ℕ → ℝ) := ∀ a b, a ≡ b [MOD m] → f a = f b

private noncomputable def q67 (M : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ range M, f n) / M

private noncomputable def q68 (P : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact if P n then 1 else 0

private theorem q36 (P : ℕ → Prop) (n : ℕ) : 0 ≤ q68 P n := by
  unfold q68
  split <;> norm_num

private theorem q37 (P : ℕ → Prop) (n : ℕ) : q68 P n ≤ 1 := by
  unfold q68
  split <;> norm_num

private theorem q27 {M : ℕ} {P : ℕ → Prop}
    (h : ∀ a b, a ≡ b [MOD M] → (P a ↔ P b)) : q62 M (q68 P) := by
  classical
  intro a b hab
  unfold q68
  simp only [h a b hab]

private theorem q50 {f g : ℕ → ℝ} (M : ℕ) (h : ∀ n < M, f n ≤ g n) :
    q67 M f ≤ q67 M g :=
  div_le_div_of_nonneg_right (sum_le_sum fun n hn => h n (mem_range.mp hn)) (by positivity)

private theorem q52 (M : ℕ) (f g : ℕ → ℝ) :
    q67 M (fun n => f n + g n) = q67 M f + q67 M g := by
  simp [q67, sum_add_distrib, add_div]

private theorem q53 (M : ℕ) (f g : ℕ → ℝ) :
    q67 M (fun n => f n - g n) = q67 M f - q67 M g := by
  simp [q67, sum_sub_distrib, sub_div]

private theorem q19 (M : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    q67 M (fun n => c * f n) = c * q67 M f := by
  simp [q67, ← mul_sum, mul_div_assoc]

private theorem q54 {M : ℕ} (hM : 0 < M) : q67 M (fun _ => 1) = 1 := by
  simp [q67, show (M : ℝ) ≠ 0 by exact_mod_cast hM.ne']

private theorem q51 (M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    q67 M (q68 P) = ((Nat.count P M : ℕ) : ℝ) / M := by
  classical
  rw [Nat.count_eq_card_filter_range]
  unfold q67
  congr 1
  calc
    (∑ n ∈ range M, q68 P n) = ∑ _n ∈ (range M).filter P, (1 : ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : P n <;> simp [q68, hn]
    _ = _ := by simp

private theorem q38 {D M : ℕ} (hD : D ∣ M) {f : ℕ → ℝ} (hf : q62 D f) :
    q62 M f := fun a b hab => hf a b (hab.of_dvd hD)

private theorem q47 {M : ℕ} {f : ℕ → ℝ} (hf : q62 M f) (q : ℕ) :
    (∑ n ∈ range (M*q), f n) = (q : ℝ) * ∑ n ∈ range M, f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply sum_congr rfl
    intro n _
    exact hf _ _ (by simp [Nat.ModEq, Nat.add_mod])

private theorem q20 {M q : ℕ} (hM : 0 < M) (hq : 0 < q) {f : ℕ → ℝ}
    (hf : q62 M f) : q67 (M*q) f = q67 M f := by
  rw [q67, q47 hf]
  unfold q67
  push_cast
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

private theorem q28 {M : ℕ} (hM : 0 < M) {f : ℕ → ℝ} (hf : q62 M f)
    (hlo : ∀ n, 0 ≤ f n) (hhi : ∀ n, f n ≤ 1) :
    Tendsto (fun N => q67 N f) atTop (𝓝 (q67 M f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hLarge : ∀ᶠ N : ℕ in atTop, (M : ℝ)/ε < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLarge] with N hN hNlarge
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdecomp : (N : ℝ) = (M : ℝ) * ((N/M : ℕ) : ℝ) + ((N%M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N M).symm
  let R := ∑ n ∈ range (N%M), f n
  have hR₀ : 0 ≤ R := sum_nonneg fun n _ => hlo n
  have hR₁ : R ≤ ((N%M : ℕ) : ℝ) := by
    have h := sum_le_sum (s := range (N%M)) (fun n _ => hhi n)
    simpa using h
  have hμ₀ : 0 ≤ q67 M f := div_nonneg (sum_nonneg fun n _ => hlo n) (by positivity)
  have hμ₁ : q67 M f ≤ 1 := by
    rw [q67, div_le_one₀ hM']
    have h := sum_le_sum (s := range M) (fun n _ => hhi n)
    simpa using h
  have hNsum : (∑ n ∈ range N, f n) =
      ((N/M : ℕ) : ℝ) * (∑ n ∈ range M, f n) + R := by
    conv_lhs => rw [← Nat.div_add_mod N M, sum_range_add, q47 hf]
    congr 1
    apply sum_congr rfl
    intro n _
    exact hf _ _ (by simp [Nat.ModEq, Nat.add_mod])
  have herr : q67 N f - q67 M f = (R - ((N%M : ℕ) : ℝ)*q67 M f)/N := by
    rw [q67, hNsum]
    have he : (N : ℝ) * q67 M f =
        ((N/M : ℕ) : ℝ) * (∑ n ∈ range M, f n) + ((N%M : ℕ) : ℝ) * q67 M f := by
      conv_lhs => rw [hdecomp, add_mul]
      rw [q67]
      field_simp
    field_simp
    linarith
  rw [Real.dist_eq, herr, abs_div, abs_of_pos hN']
  have hMr : ((N%M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.mod_lt N hM).le
  have hμR₀ : 0 ≤ ((N%M : ℕ) : ℝ) * q67 M f := by positivity
  have hμR₁ : ((N%M : ℕ) : ℝ) * q67 M f ≤ ((N%M : ℕ) : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ₁ (by positivity : 0 ≤ ((N%M : ℕ) : ℝ))
  apply (div_lt_iff₀ hN').mpr
  have hbound := (div_lt_iff₀ hε).mp hNlarge
  rw [abs_lt]
  constructor <;> linarith

private theorem q29 {m : ℕ} [NeZero m] (f : ℕ → ℝ) :
    (∑ a ∈ range m, f a) = ∑ z : ZMod m, f z.val := by
  classical
  apply sum_bij (fun a : ℕ => fun _ => (a : ZMod m))
  · intro a ha
    exact mem_univ _
  · intro a ha b hb h
    have h' := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
      ZMod.val_natCast_of_lt (mem_range.mp hb)] using h'
  · intro z _
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt _), ZMod.natCast_zmod_val z⟩
  · intro a ha
    rw [ZMod.val_natCast_of_lt (mem_range.mp ha)]

private theorem q55 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    {f g : ℕ → ℝ} (hf : q62 m f) (hg : q62 n g) :
    q67 (m*n) (fun a => f a*g a) = q67 m f * q67 n g := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (m*n) := ⟨(mul_pos hm hn).ne'⟩
  let e := ZMod.chineseRemainder h
  have he (z : ZMod (m*n)) : e z = ((z.val : ZMod m),(z.val : ZMod n)) := by
    calc
      _ = e (z.val : ZMod (m*n)) := congrArg e (ZMod.natCast_zmod_val z).symm
      _ = _ := by rw [map_natCast]; rfl
  have hsum : (∑ a ∈ range (m*n), f a*g a) =
      (∑ a ∈ range m, f a) * (∑ a ∈ range n, g a) := by
    calc
      _ = ∑ z : ZMod (m*n), f z.val*g z.val := q29 _
      _ = ∑ z : ZMod (m*n), f (e z).1.val * g (e z).2.val := by
        apply sum_congr rfl
        intro z _
        congr 1
        · apply hf
          apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
          rw [ZMod.natCast_zmod_val, he]
        · apply hg
          apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
          rw [ZMod.natCast_zmod_val, he]
      _ = ∑ z : ZMod m × ZMod n, f z.1.val*g z.2.val :=
        e.toEquiv.sum_comp (fun z => f z.1.val*g z.2.val)
      _ = _ := by rw [Fintype.sum_prod_type, q29 f, q29 g, sum_mul]; simp_rw [mul_sum]
  simp only [q67, hsum, Nat.cast_mul, div_mul_div_comm]

private theorem q56 (P Q : ℕ → Prop) (a : ℕ) :
    q68 (fun n => P n ∧ Q n) a = q68 P a * q68 Q a := by
  classical
  by_cases hP : P a <;> by_cases hQ : Q a <;> simp [q68, hP, hQ]

private theorem q48 (P : ℕ → Prop) (a : ℕ) :
    q68 (fun n => ¬P n) a = 1-q68 P a := by
  classical
  by_cases hp : P a <;> simp [q68, hp]

private theorem q39 {d M : ℕ} (hd : d ∣ M) : q62 M (q68 (d ∣ ·)) := by
  apply q27
  intro a b h
  have he : a%d = b%d := h.of_dvd hd
  simp only [Nat.dvd_iff_mod_eq_zero, he]

private theorem q57 {d M : ℕ} (hM : 0 < M) (hd : d ∣ M) :
    q67 M (q68 (d ∣ ·)) = 1/(d : ℝ) := by
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hd hM
  obtain ⟨q, rfl⟩ := hd
  have hq : 0 < q := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hM
  rw [q20 hd₀ hq (q39 dvd_rfl)]
  unfold q67
  congr 1
  rw [sum_eq_single_of_mem 0 (by simpa using hd₀)]
  · simp [q68]
  · intro a ha ha₀
    have had : ¬ d ∣ a := fun h => (mem_range.mp ha).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₀) h)
    simp [q68, had]

private def q58 (P : Finset ℕ) (E : ℕ) : ℕ := ∏ p ∈ P, p^E

private theorem q30 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (E : ℕ) :
    0 < q58 P E := prod_pos fun p hp => pow_pos (hP p hp).pos E

private theorem q31 {p E : ℕ} {P : Finset ℕ} (hp : p ∈ P) (hE : 0 < E) :
    p ∣ q58 P E := dvd_trans (dvd_pow_self p hE.ne') (dvd_prod_of_mem _ hp)

private def gap (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n

private theorem q40 {P : Finset ℕ} {E : ℕ} (hE : 0 < E) :
    q62 (q58 P E) (q68 (gap P)) := by
  apply q27
  intro a b h
  have he (p : ℕ) (hp : p ∈ P) : a%p = b%p := h.of_dvd (q31 hp hE)
  unfold gap
  constructor <;> intro hgap p hp <;> specialize hgap p hp
  · simpa only [Nat.dvd_iff_mod_eq_zero, ←he p hp] using hgap
  · simpa only [Nat.dvd_iff_mod_eq_zero, he p hp] using hgap

private theorem q15 {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hQ : ∀ q ∈ Q, q.Prime) (h : Disjoint P Q) (E : ℕ) :
    (q58 P E).Coprime (q58 Q E) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  have hne : p ≠ q := fun h' => disjoint_left.mp h hp (h' ▸ hq)
  exact (((Nat.coprime_primes (hP p hp) (hQ q hq)).mpr hne).pow_left _).pow_right _

private theorem q59 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {E : ℕ} (hE : 0 < E) :
    q67 (q58 P E) (q68 (gap P)) = ∏ p ∈ P, (1-1/(p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [q58, q67, q68, gap]
  | @insert p P hp ih =>
    have hP' (q : ℕ) (hq : q ∈ P) : q.Prime := hP q (mem_insert_of_mem hq)
    have hp' := hP p (mem_insert_self _ _)
    have hpow : 0 < p^E := pow_pos hp'.pos _
    have hco : (p^E).Coprime (q58 P E) := by
      simpa [q58] using q15 (P := {p}) (Q := P)
        (fun q hq => by simpa using (mem_singleton.mp hq ▸ hp')) hP'
        (by simpa using hp) E
    have hfg : q68 (gap (insert p P)) =
        (fun a => q68 (fun n => ¬p ∣ n) a * q68 (gap P) a) := by
      funext a
      rw [← q56]
      have he : gap (insert p P) a ↔ ¬ p ∣ a ∧ gap P a := by simp [gap]
      by_cases hp : gap (insert p P) a
      · simp [q68, hp, he.mp hp]
      · have hh : ¬ (¬ p ∣ a ∧ gap P a) := fun h => hp (he.mpr h)
        simp only [q68, if_neg hp, if_neg hh]
    have hM : q58 (insert p P) E = p^E * q58 P E := prod_insert hp
    rw [hM, hfg, q55 hpow (q30 hP' E) hco _ (q40 hE), prod_insert hp, ih hP']
    have hd : p ∣ p^E := dvd_pow_self _ hE.ne'
    · rw [show q68 (fun n => ¬ p ∣ n) = (fun n => 1-q68 (p ∣ ·) n) from funext (q48 _) ,
        q53, q54 hpow, q57 hpow hd]
    · apply q27
      intro a b hab
      have he : a%p = b%p := hab.of_dvd (dvd_pow_self p hE.ne')
      simp only [Nat.dvd_iff_mod_eq_zero, he]

private theorem q16 (N p : ℕ) (hp : 0 < p) :
    (N : ℝ)/p ≤ ((N/p : ℕ) : ℝ) + 1 := by
  apply (div_le_iff₀ (by exact_mod_cast hp : 0 < (p : ℝ))).mpr
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ N hp).le

private theorem q41 {n : ℕ} (hn : 0 < n) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ)*Real.log p := by
  have hprod : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    Real.log n = Real.log ((∏ p ∈ n.primeFactors, p^(n.factorization p) : ℕ) : ℝ) := by rw [hprod]
    _ = _ := by
      push_cast
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)

private theorem q25 (Y : ℕ) :
    (∑ p ∈ Nat.primesLE Y, Real.log p) ≤ Real.log 4 * Y := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (by positivity)

private theorem q10 {Y : ℕ} (hY : 0 < Y) :
    (∑ p ∈ Nat.primesLE Y, Real.log p / (p : ℝ)) ≤ Real.log Y + Real.log 4 := by
  let P := Nat.primesLE Y
  have hY' : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ Y := ⟨(Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hp).1⟩
  have hfac (p : ℕ) (hp : p.Prime) : Y/p ≤ Y.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p Y < Nat.log p Y + 2 by omega)]
    simpa only [pow_one] using
      (single_le_sum (f := fun i : ℕ => Y/p^i) (fun _ _ => Nat.zero_le _)
        (mem_Ico.mpr (show 1 ≤ (1 : ℕ) ∧ 1 < Nat.log p Y + 2 by omega)))
  have hmul : (Y : ℝ) * (∑ p ∈ P, Real.log p / (p : ℝ)) ≤
      Real.log Y.factorial + ∑ p ∈ P, Real.log p := by
    rw [mul_sum, q41 (Nat.factorial_pos Y)]
    calc
      _ ≤ ∑ p ∈ P, ((Y.factorial.factorization p : ℝ)+1) * Real.log p := by
        apply sum_le_sum
        intro p hP
        have hq := (hp p hP).1
        have hbound := (q16 Y p hq.pos).trans
          (add_le_add_left (show ((Y/p : ℕ) : ℝ) ≤ (Y.factorial.factorization p : ℝ) by
            exact_mod_cast hfac p hq) 1)
        rw [show (Y : ℝ) * (Real.log p / (p : ℝ)) = ((Y : ℝ)/p)*Real.log p by ring]
        apply mul_le_mul_of_nonneg_right hbound
        exact Real.log_natCast_nonneg p
      _ = (∑ p ∈ P, (Y.factorial.factorization p : ℝ)*Real.log p) + ∑ p ∈ P, Real.log p := by
        simp only [add_mul, one_mul, sum_add_distrib]
      _ ≤ _ := by
        apply add_le_add_left
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
          mul_nonneg (by positivity) (Real.log_natCast_nonneg p))
        intro p hP
        obtain ⟨hp, hpY⟩ := hp p hP
        exact Nat.mem_primeFactors.mpr
          ⟨hp, hp.dvd_factorial.mpr hpY, Nat.factorial_ne_zero _⟩
  have hlog : Real.log Y.factorial ≤ (Y : ℝ)*Real.log Y := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos Y)
    exact_mod_cast Nat.factorial_le_pow Y
  have hθ := q25 Y
  apply (mul_le_mul_iff_of_pos_left hY').mp
  linarith

private theorem q60 {α : Type*} (M : ℕ) (S : Finset α) (f : α → ℕ → ℝ) :
    q67 M (fun n => ∑ a ∈ S, f a n) = ∑ a ∈ S, q67 M (f a) := by
  simp only [q67, sum_div]
  rw [sum_comm]

private theorem q2 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (E p : ℕ) :
    (q58 P E).factorization p = if p ∈ P then E else 0 := by
  classical
  rw [q58, Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hP q hq).ne_zero)]
  rw [show (∑ q ∈ P, (q^E).factorization p) = ∑ q ∈ P, if q=p then E else 0 from by
    apply sum_congr rfl
    intro q hq
    rw [(hP q hq).factorization_pow, Finsupp.single_apply]]
  simp

private theorem q42 (M : ℕ) (a b : ℕ) (h : a ≡ b [MOD M]) :
    a.gcd M = b.gcd M := by
  have H (x : ℕ) : x.gcd M = (x%M).gcd M := by
    rw [Nat.gcd_comm x M, Nat.gcd_rec]
  rw [H a, H b, show a%M = b%M from h]

private theorem q21 {p : ℕ} (hp : p.Prime) (E : ℕ) :
    (∑ j ∈ Icc 1 E, (1 : ℝ)/(p : ℝ)^j) ≤ 2/(p : ℝ) := by
  let z := (p : ℝ)⁻¹
  have hz₀ : 0 ≤ z := by dsimp [z]; positivity
  have hz₁ : z ≤ 1/2 := by
    dsimp [z]
    rw [inv_le_iff_one_le_mul₀ (by exact_mod_cast hp.pos)]
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hz : z < 1 := by linarith
  have hr : insert 0 (Icc 1 E) = range (E+1) := by
    ext j
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  have hgeom := (summable_geometric_of_lt_one hz₀ hz).sum_le_tsum (range (E+1)) (fun j _ =>
    pow_nonneg hz₀ _)
  rw [tsum_geometric_of_lt_one hz₀ hz, ← hr, sum_insert (by simp : (0 : ℕ) ∉ Icc 1 E), pow_zero] at hgeom
  have hbound : (1-z)⁻¹ ≤ 1+2*z := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-z)).mpr
    nlinarith [mul_nonneg hz₀ (show 0 ≤ 1-2*z by linarith)]
  simp only [one_div, ← inv_pow]
  change (∑ j ∈ Icc 1 E, z^j) ≤ 2*z
  linarith

private theorem q49 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (E n : ℕ) :
    Real.log (n.gcd (q58 P E)) =
      ∑ p ∈ P, ∑ j ∈ Icc 1 E, Real.log p * q68 (p^j ∣ ·) n := by
  classical
  let M := q58 P E
  let a := n.gcd M
  have hM : 0 < M := q30 hP E
  have ha : 0 < a := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right n M) hM
  have hfac : a.factorization ≤ M.factorization :=
    (Nat.factorization_le_iff_dvd ha.ne' hM.ne').mpr (Nat.gcd_dvd_right _ _)
  have hsubset : a.primeFactors ⊆ P := by
    intro p hp
    have hv := (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd ha.ne'
      (Nat.mem_primeFactors.mp hp).2.1
    have := hfac p
    change a.factorization p ≤ (q58 P E).factorization p at this
    rw [q2 hP] at this
    by_contra! hn
    simp [hn] at this
    omega
  have hsum (p : ℕ) (hp : p ∈ P) :
      (∑ j ∈ Icc 1 E, q68 (p^j ∣ ·) n) = (a.factorization p : ℝ) := by
    let v := a.factorization p
    have hvE : v ≤ E := by
      have := hfac p
      simpa only [M, q2 hP, if_pos hp] using this
    have hJ : ((Icc 1 E).filter (fun j => p^j ∣ n)) = Icc 1 v := by
      ext j
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, hd⟩
        have hpow : p^j ∣ M := (pow_dvd_pow p h₂).trans (dvd_prod_of_mem _ hp)
        exact ⟨h₁, ((hP p hp).pow_dvd_iff_le_factorization ha.ne').mp (Nat.dvd_gcd hd hpow)⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨⟨h₁, h₂.trans hvE⟩,
          (((hP p hp).pow_dvd_iff_le_factorization ha.ne').mpr h₂).trans (Nat.gcd_dvd_left n M)⟩
    calc
      _ = ∑ _j ∈ (Icc 1 E).filter (fun j => p^j ∣ n), (1 : ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases h : p^j ∣ n <;> simp [q68, h]
      _ = _ := by simp [hJ, Nat.card_Icc, v]
  have hlog : (∑ p ∈ a.primeFactors, (a.factorization p : ℝ)*Real.log p) =
      ∑ p ∈ P, (a.factorization p : ℝ)*Real.log p := by
    apply sum_subset hsubset
    intro p _ hp
    have hnz : a.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    simp [hnz]
  rw [q41 ha, hlog]
  apply sum_congr rfl
  intro p hp
  rw [← mul_sum, hsum p hp, mul_comm]

private theorem q32 (Y : ℕ) (hY : 0 < Y) (E : ℕ) :
    q67 (q58 (Nat.primesLE Y) E) (fun n => Real.log (n.gcd (q58 (Nat.primesLE Y) E))) ≤
      2 * (Real.log Y + Real.log 4) := by
  let P := Nat.primesLE Y
  let M := q58 P E
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp h).2
  have hM : 0 < M := q30 hp E
  calc
    _ = ∑ p ∈ P, Real.log p * ∑ j ∈ Icc 1 E, 1 / (p : ℝ)^j := by
      have he : (fun n => Real.log (n.gcd M)) =
          (fun n => ∑ p ∈ P, ∑ j ∈ Icc 1 E, Real.log p * q68 (p^j ∣ ·) n) :=
        funext (q49 hp E)
      change q67 M (fun n => Real.log (n.gcd M)) = _
      rw [he]
      simp_rw [q60, q19]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      congr 1
      have hd : p^j ∣ M := (pow_dvd_pow p (mem_Icc.mp hj).2).trans (dvd_prod_of_mem _ hp)
      rw [q57 hM hd, Nat.cast_pow]
    _ ≤ ∑ p ∈ P, 2 * (Real.log p/(p : ℝ)) := by
      refine sum_le_sum fun p h => ?_
      calc
        _ ≤ Real.log p * (2/(p : ℝ)) :=
          mul_le_mul_of_nonneg_left (q21 (hp p h) E) (Real.log_natCast_nonneg p)
        _ = _ := by ring
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (q10 hY) (by norm_num)

private theorem q22 (Y : ℕ) (hY : 4 ≤ Y) (E r : ℕ) (hr : 0 < r) :
    q67 (q58 (Nat.primesLE Y) E) (q68 (fun n => Y^r < n.gcd (q58 (Nat.primesLE Y) E))) ≤
      4/(r : ℝ) := by
  let M := q58 (Nat.primesLE Y) E
  have hM : 0 < M := q30 (fun p hp => (Nat.mem_primesLE.mp hp).2) E
  have hY' : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlog : 0 < Real.log Y := Real.log_pos hY'
  have hμ : ((r : ℝ)*Real.log Y) * q67 M (q68 (fun n => Y^r < n.gcd M)) ≤
      2 * (Real.log Y + Real.log 4) := by
    rw [← q19]
    refine (q50 M (fun n _ => ?_)).trans (q32 Y (by omega) E)
    have ha : 0 < n.gcd M := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hM
    classical
    by_cases h : Y^r < n.gcd M
    · rw [q68, if_pos h, mul_one, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h.le)
    · simp only [q68, if_neg h, mul_zero]
      exact Real.log_natCast_nonneg _
  have h₄ : Real.log 4 ≤ Real.log Y :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hY)
  have hμ' : ((r : ℝ)*Real.log Y) * q67 M (q68 (fun n => Y^r < n.gcd M)) ≤ 4*Real.log Y :=
    hμ.trans (by linarith)
  apply (mul_le_mul_iff_of_pos_right (mul_pos hr' hlog)).mp
  calc
    _ = ((r : ℝ)*Real.log Y) * q67 M (q68 (fun n => Y^r < n.gcd M)) := by ring
    _ ≤ 4*Real.log Y := hμ'
    _ = _ := by field_simp [ne_of_gt hr']

private def q66 (Y Z : ℕ) : Finset ℕ := Nat.primesLE Z \ Nat.primesLE Y

private theorem q43 {Y Z p : ℕ} (h : p ∈ q66 Y Z) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2

private theorem q3 {Y r E : ℕ} (hY : 4 ≤ Y) (_hr : 0 < r) (hE : 0 < E) :
    Real.exp (-2*(4*(r : ℝ)+1)) ≤ q67 (q58 (q66 Y ((Y^r)^4)) E)
      (q68 (gap (q66 Y ((Y^r)^4)))) := by
  let Z := (Y^r)^4
  let B := q66 Y Z
  have hY₀ : 0 < Y := by omega
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hYlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hweights : (∑ p ∈ B, (1 : ℝ)/(p : ℝ)) ≤ 4*(r : ℝ)+1 := by
    apply (mul_le_mul_iff_of_pos_left hYlog).mp
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ B, Real.log p/(p : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hp' := q43 hp
        have hlt : Y < p := by
          by_contra! h
          exact (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h, hp'⟩)
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Real.log_le_log (by exact_mod_cast hY₀) (by exact_mod_cast hlt.le)
      _ ≤ ∑ p ∈ Nat.primesLE Z, Real.log p/(p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ =>
          div_nonneg (Real.log_natCast_nonneg p) (by positivity))
      _ ≤ Real.log Z + Real.log 4 := q10 hZ
      _ ≤ _ := by
        have h₄ : Real.log 4 ≤ Real.log Y := Real.log_le_log (by norm_num) (by exact_mod_cast hY)
        dsimp [Z]
        push_cast
        rw [Real.log_pow, Real.log_pow]
        push_cast
        linarith
  have hexp (p : ℕ) (hp : p ∈ B) : Real.exp (-(2*(1/(p : ℝ)))) ≤ 1-1/(p : ℝ) := by
    let x := 1/(p : ℝ)
    have hx₀ : 0 ≤ x := by dsimp [x]; positivity
    have hx₁ : x ≤ 1/2 := by
      dsimp [x]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact_mod_cast (q43 hp).two_le
    change Real.exp (-(2*x)) ≤ 1-x
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
    nlinarith [mul_nonneg hx₀ (show 0 ≤ 1-2*x by linarith)]
  have hprod : Real.exp (-(2*(∑ p ∈ B, (1 : ℝ)/(p : ℝ)))) ≤
      ∏ p ∈ B, (1-1/(p : ℝ)) := by
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod (fun _ _ => Real.exp_nonneg _) hexp
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    (hprod.trans_eq (q59 B (fun _ hp => q43 hp) hE).symm)

private theorem q33 {Y Z : ℕ} (hYZ : Y ≤ Z) (E : ℕ) :
    q58 (Nat.primesLE Z) E = q58 (Nat.primesLE Y) E * q58 (q66 Y Z) E := by
  have hsub : Nat.primesLE Y ⊆ Nat.primesLE Z := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hYZ, (Nat.mem_primesLE.mp hp).2⟩
  unfold q58 q66
  rw [← prod_union (disjoint_sdiff : Disjoint (Nat.primesLE Y) (Nat.primesLE Z \ Nat.primesLE Y))]
  rw [union_sdiff_of_subset hsub]

private theorem q11 {Y Z : ℕ} (hYZ : Y ≤ Z) (E : ℕ) :
    q58 (Nat.primesLE Y) E ∣ q58 (Nat.primesLE Z) E :=
  ⟨_, q33 hYZ E⟩

private theorem q12 {Y Z E : ℕ} (hYZ : Y ≤ Z) {f g : ℕ → ℝ}
    (hf : q62 (q58 (Nat.primesLE Y) E) f) (hg : q62 (q58 (q66 Y Z) E) g) :
    q67 (q58 (Nat.primesLE Z) E) (fun a => f a * g a) =
      q67 (q58 (Nat.primesLE Y) E) f * q67 (q58 (q66 Y Z) E) g := by
  have hP (p : ℕ) (h : p ∈ Nat.primesLE Y) : p.Prime := (Nat.mem_primesLE.mp h).2
  have hQ (p : ℕ) (h : p ∈ q66 Y Z) : p.Prime := q43 h
  have hd : Disjoint (Nat.primesLE Y) (q66 Y Z) := by unfold q66; exact disjoint_sdiff
  rw [q33 hYZ]
  exact q55 (q30 hP E) (q30 hQ E) (q15 hP hQ hd E) hf hg

private theorem q34 {Y Z E : ℕ} (hYZ : Y ≤ Z) (hE : 0 < E) (r : ℕ)
    (A : ℕ → Prop) (hA : q62 (q58 (Nat.primesLE Y) E) (q68 A)) :
    let B := gap (q66 Y Z)
    let C := fun n : ℕ => Y^r < n.gcd (q58 (Nat.primesLE Y) E)
    q67 (q58 (Nat.primesLE Z) E) (q68 (fun n => A n ∧ ¬(B n ∧ ¬C n))) ≤
      (1-q67 (q58 (q66 Y Z) E) (q68 B)) * q67 (q58 (Nat.primesLE Y) E) (q68 A) +
      q67 (q58 (q66 Y Z) E) (q68 B) * q67 (q58 (Nat.primesLE Y) E) (q68 C) := by
  dsimp
  let B := gap (q66 Y Z)
  let C := fun n : ℕ => Y^r < n.gcd (q58 (Nat.primesLE Y) E)
  let I := q58 (Nat.primesLE Y) E
  let J := q58 (q66 Y Z) E
  let K := q58 (Nat.primesLE Z) E
  have hB₀ : q62 J (q68 B) := q40 hE
  have hB₁ : q62 J (q68 (fun n => ¬ B n)) := by
    intro a b hab
    rw [q48, q48, hB₀ _ _ hab]
  have hC : q62 I (q68 C) := q27 fun a b hab => by dsimp [C]; rw [q42 _ _ _ hab]
  have hJ : 0 < J := q30 (fun _ hp => q43 hp) E
  have hBμ : q67 J (q68 (fun n => ¬B n)) = 1-q67 J (q68 B) := by
    rw [show q68 (fun n => ¬B n) = (fun n => 1-q68 B n) from funext (q48 _), q53, q54 hJ]
  calc
    _ ≤ q67 K (fun n => q68 A n * q68 (fun n => ¬B n) n + q68 C n * q68 B n) := by
      apply q50
      intro n _
      change q68 (fun n => A n ∧ ¬(B n ∧ ¬C n)) n ≤ _
      classical
      by_cases ha : A n <;> by_cases hb : B n <;> by_cases hc : C n <;> norm_num [q68, ha,hb,hc]
    _ = q67 I (q68 A) * q67 J (q68 (fun n => ¬ B n)) +
        q67 I (q68 C) * q67 J (q68 B) := by
      rw [q52, q12 hYZ hA hB₁, q12 hYZ hC hB₀]
    _ = _ := by rw [hBμ]; ring

private theorem q7 (Y N : ℕ) (hY : 0 < Y) :
    (∑ d ∈ Ioc Y N, 1/(d : ℝ)^2) ≤ 1/(Y : ℝ) := by
  by_cases hYN : Y ≤ N
  · have ht (d : ℕ) (hd : d ∈ Ioc Y N) :
        1/(d : ℝ)^2 ≤ 1/((d-1 : ℕ) : ℝ) - 1/(d : ℝ) := by
      have hd₁ : 1 < d := (show 1 ≤ Y from hY).trans_lt (mem_Ioc.mp hd).1
      have hdR : (1 : ℝ) < d := by exact_mod_cast hd₁
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have h₁ : (d : ℝ) ≠ 0 := by positivity
      have h₂ : (d : ℝ) - 1 ≠ 0 := by linarith
      rw [show (1 : ℝ)/((d : ℝ)-1)-1/(d : ℝ) = 1/(((d : ℝ)-1)*(d : ℝ)) by
        field_simp [h₁, h₂]; ring]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have htelescope : (∑ d ∈ Ioc Y N, ((1 : ℝ)/((d-1 : ℕ) : ℝ) - 1/(d : ℝ))) =
        1/(Y : ℝ) - 1/(N : ℝ) := by
      let f (i : ℕ) := (1 : ℝ)/((Y+i : ℕ) : ℝ)
      calc
        _ = ∑ j ∈ range (N-Y), (f j - f (j+1)) := by
          symm
          apply sum_bij (fun j : ℕ => fun _ => Y+j+1)
          · intro j hj
            have := mem_range.mp hj
            exact mem_Ioc.mpr (by omega)
          · intro j hj k hk he
            omega
          · intro d hd
            have := mem_Ioc.mp hd
            exact ⟨d-Y-1, mem_range.mpr (by omega), by omega⟩
          · intro j _
            simp only [f, Nat.add_succ_sub_one, Nat.add_assoc]
        _ = -(∑ j ∈ range (N-Y), (f (j+1)-f j)) := by
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [sum_range_sub]; simp only [f, Nat.add_zero, Nat.add_sub_of_le hYN]; ring
    exact (sum_le_sum ht).trans (htelescope.le.trans (sub_le_self _ (by positivity)))
  · have he : Ioc Y N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      have := mem_Ioc.mp hd
      omega
    rw [he, sum_empty]
    positivity

private theorem q6 (Y N : ℕ) (hY : 0 < Y) (hN : 0 < N) :
    q67 N (fun n => q18 n Y) ≤ 1/(Y : ℝ) := by
  classical
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm (n : ℕ) (hn : n < N) :
      q18 n Y = ∑ d ∈ Ioc Y N, (1/(d : ℝ))*q68 (fun a => a ≠ 0 ∧ d ∣ a) n := by
    have he : n.divisors.filter (fun d => Y < d) = (Ioc Y N).filter (fun d => n ≠ 0 ∧ d ∣ n) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
      constructor
      · rintro ⟨⟨hd, hn₀⟩, hYd⟩
        exact ⟨⟨hYd, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hd).trans hn.le⟩, hn₀, hd⟩
      · rintro ⟨⟨hYd,_⟩, hn₀, hd⟩
        exact ⟨⟨hd, hn₀⟩, hYd⟩
    rw [q18, he, sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h : n ≠ 0 ∧ d ∣ n <;> simp [q68, h]
  have hmean : q67 N (fun n => q18 n Y) =
      ∑ d ∈ Ioc Y N, (1/(d : ℝ))*q67 N (q68 (fun a => a ≠ 0 ∧ d ∣ a)) := by
    calc
      _ = q67 N (fun n => ∑ d ∈ Ioc Y N, (1/(d : ℝ))*q68 (fun a => a ≠ 0 ∧ d ∣ a) n) := by
        unfold q67
        rw [sum_congr rfl (fun n hn => hterm n (mem_range.mp hn))]
      _ = _ := by simp_rw [q60, q19]
  rw [hmean]
  refine (sum_le_sum (g := fun d : ℕ => 1/(d : ℝ)^2) (fun d hd => ?_)).trans (q7 Y N hY)
  have hd₀ : 0 < d := hY.trans (mem_Ioc.mp hd).1
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd₀
  have hs : q67 N (q68 (fun a => a ≠ 0 ∧ d ∣ a)) ≤ 1/(d : ℝ) := by
    rw [q51, Nat.count_eq_card_filter_range]
    have hc : ((range N).filter (fun a => a ≠ 0 ∧ d ∣ a)).card = (N-1)/d := by
      conv_lhs => rw [show N = (N-1).succ by omega]
      exact Nat.card_multiples' (N-1) d
    rw [hc]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (1 : ℝ)/(d : ℝ)*N = (N : ℝ)/d by ring]
    apply (le_div_iff₀ hdR).mpr
    have hh := Nat.div_mul_le_self (N-1) d
    exact_mod_cast hh.trans (Nat.sub_le _ _)
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1 : ℝ)/(d : ℝ) by positivity)
  convert hh using 1
  ring

private def q64 (A r : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 => ((q64 A r j)^r)^4

private theorem q44 (A r j : ℕ) (hr : 0 < r) :
    q64 A r j ≤ q64 A r (j+1) :=
  (Nat.le_self_pow hr.ne' _).trans (Nat.le_self_pow (by decide : 4 ≠ (0 : ℕ)) _)

private theorem q45 (A r : ℕ) (hr : 0 < r) : Monotone (q64 A r) :=
  monotone_nat_of_le_succ (fun j => q44 A r j hr)

private def q65 (A r E j n : ℕ) : ℕ := n.gcd (q58 (Nat.primesLE (q64 A r j)) E)

private def q69 (A r E j n : ℕ) : Prop :=
  gap (q66 (q64 A r j) (q64 A r (j+1))) n ∧ q65 A r E j n ≤ (q64 A r j)^r

private def q63 (A r E L n : ℕ) : Prop := ∀ j < L, ¬ q69 A r E j n

private theorem q17 {A r E : ℕ} (hr : 0 < r) (hE : 0 < E) (k : ℕ) :
    q62 (q58 (Nat.primesLE (q64 A r k)) E) (q68 (q63 A r E k)) := by
  apply q27
  intro a b hab
  have he (j : ℕ) (hj : j < k) : q69 A r E j a ↔ q69 A r E j b := by
    let y := q64 A r j
    let z := q64 A r (j+1)
    have hyz := q44 A r j hr
    have hz := q11 (q45 A r hr (show j+1 ≤ k from hj)) E
    have ha := hab.of_dvd ((q11 hyz E).trans hz)
    have hb := hab.of_dvd ((show q58 (q66 y z) E ∣ q58 (Nat.primesLE z) E from
      ⟨_, (q33 hyz E).trans (mul_comm _ _)⟩).trans hz)
    change (gap (q66 y z) a ∧ a.gcd (q58 (Nat.primesLE y) E) ≤ y^r) ↔
      (gap (q66 y z) b ∧ b.gcd (q58 (Nat.primesLE y) E) ≤ y^r)
    rw [q42 _ _ _ ha]
    apply and_congr_left
    intro _
    unfold gap
    constructor <;> intro hg p hp
    · specialize hg p hp
      simpa only [Nat.dvd_iff_mod_eq_zero, ←show a%p = b%p from hb.of_dvd (q31 hp hE)] using hg
    · specialize hg p hp
      simpa only [Nat.dvd_iff_mod_eq_zero, show a%p = b%p from hb.of_dvd (q31 hp hE)] using hg
  constructor <;> intro ht j hj
  · exact fun h => ht j hj ((he j hj).mpr h)
  · exact fun h => ht j hj ((he j hj).mp h)

private theorem q8 {A r E : ℕ} (hA : 4 ≤ A) (hr : 0 < r) (hE : 0 < E) (k : ℕ) :
    q67 (q58 (Nat.primesLE (q64 A r k)) E) (q68 (q63 A r E k)) ≤
      4/(r : ℝ) + (1-Real.exp (-2*(4*(r : ℝ)+1)))^k := by
  let ρ := Real.exp (-2*(4*(r : ℝ)+1))
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
  induction k with
  | zero =>
    have hM : 0 < q58 (Nat.primesLE A) E :=
      q30 (fun _ hp => (Nat.mem_primesLE.mp hp).2) E
    rw [show q64 A r 0 = A from rfl,
      show q68 (q63 A r E 0) = (fun _ => 1) from by
        funext n; simp [q68, q63], q54 hM, pow_zero]
    linarith [show 0 ≤ (4 : ℝ)/(r : ℝ) by positivity]
  | succ k ih =>
    let y := q64 A r k
    let z := q64 A r (k+1)
    let I := q58 (Nat.primesLE y) E
    let J := q58 (q66 y z) E
    let g := q67 J (q68 (gap (q66 y z)))
    have hy : 4 ≤ y := hA.trans (q45 A r hr (Nat.zero_le k))
    have hyz : y ≤ z := q44 A r k hr
    have hgρ : ρ ≤ g := q3 hy hr hE
    have hg₀ : 0 ≤ g := hρ.le.trans hgρ
    have hg₁ : g ≤ 1 := (q50 J (fun n _ => q37 _ _)).trans_eq
      (q54 (q30 (fun _ hp => q43 hp) E))
    have hEq : q68 (q63 A r E (k+1)) =
        q68 (fun n => q63 A r E k n ∧ ¬ (gap (q66 y z) n ∧ ¬ y^r < n.gcd I)) := by
      funext n
      have he : q63 A r E (k+1) n ↔
          q63 A r E k n ∧ ¬ (gap (q66 y z) n ∧ ¬ y^r < n.gcd I) := by
        rw [not_lt]
        constructor
        · intro h
          exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), fun h' => h k (Nat.lt_succ_self _) h'⟩
        · rintro ⟨h₁,h₂⟩ j hj
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · exact h₁ j h
          · exact h₂
      classical
      by_cases h : q63 A r E (k+1) n
      · simp only [q68, if_pos h, if_pos (he.mp h)]
      · have hn : ¬ (q63 A r E k n ∧ ¬(gap (q66 y z) n ∧ ¬y^r<n.gcd I)) := fun hh => h (he.mpr hh)
        simp only [q68, if_neg h, if_neg hn]
    rw [hEq]
    have hs := q34 hyz hE r (q63 A r E k) (q17 hr hE k)
    have hbig := q22 y hy E r hr
    calc
      _ ≤ (1-g)*q67 I (q68 (q63 A r E k)) +
           g*q67 I (q68 (fun n => y^r < n.gcd I)) := hs
      _ ≤ (1-g)*(4/(r : ℝ)+(1-ρ)^k) + g*(4/(r : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hg₁)) (mul_le_mul_of_nonneg_left hbig hg₀)
      _ = 4/(r : ℝ) + (1-g)*(1-ρ)^k := by ring
      _ ≤ _ := by
        change _ ≤ 4/(r : ℝ)+(1-ρ)^(k+1)
        rw [pow_succ, mul_comm ((1-ρ)^k)]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hgρ 1)
          (pow_nonneg (sub_nonneg.mpr hρ₁) k)) _

private theorem q23 {A r E j n : ℕ} (hn : 0 < n)
    (hE : q64 A r (j+1) ≤ E) (hg : q69 A r E j n)
    (ht : q18 n (q64 A r (j+1)) < 1/((q64 A r j : ℝ)^r)) :
    n.Pseudoperfect ↔ (q65 A r E j n).Pseudoperfect := by
  let y := q64 A r j
  let z := q64 A r (j+1)
  let M := q58 (Nat.primesLE y) E
  let b := n.gcd M
  have hP (p : ℕ) (hp : p ∈ Nat.primesLE y) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hM : 0 < M := q30 hP E
  have hbn : b ∣ n := Nat.gcd_dvd_left n M
  have hb : 0 < b := Nat.pos_of_dvd_of_pos hbn hn
  have hcut (a : ℕ) (ha : a ∣ n) (haz : a ≤ z) : a ∣ b := by
    have ha₀ : 0 < a := Nat.pos_of_dvd_of_pos ha hn
    apply Nat.dvd_gcd ha
    apply (Nat.factorization_le_iff_dvd ha₀.ne' hM.ne').mp
    intro p
    change a.factorization p ≤ (q58 (Nat.primesLE y) E).factorization p
    rw [q2 hP]
    by_cases hp : p ∈ a.primeFactors
    · obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      have hpz := (Nat.le_of_dvd ha₀ hdiv).trans haz
      have hpy : p ≤ y := by
        by_contra h
        have hpB : p ∈ q66 y z :=
          mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpz, hprime⟩, fun h2 => h (Nat.mem_primesLE.mp h2).1⟩
        exact hg.1 p hpB (hdiv.trans ha)
      rw [if_pos (Nat.mem_primesLE.mpr ⟨hpy,hprime⟩)]
      by_contra! hv
      have hdvd := (hprime.pow_dvd_iff_le_factorization ha₀.ne').mpr (show E ≤ a.factorization p by omega)
      have hpow := Nat.le_of_dvd ha₀ hdvd
      have hp₂ : 2^E ≤ p^E := Nat.pow_le_pow_left hprime.two_le _
      have hh := E.lt_two_pow_self
      omega
    · have hf : a.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hp
      simp [hf]
  have hbdy : (b : ℝ) ≤ (y : ℝ)^r := by exact_mod_cast hg.2
  have ht' : q18 n z < 1/(b : ℝ) :=
    ht.trans_le (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hb) hbdy)
  obtain ⟨c,hc⟩ := hbn
  have hc' : 0 < c := by
    by_contra! hh
    have hc₀ : c = 0 := by omega
    simp [hc₀] at hc
    omega
  have he : n = c*b := hc.trans (mul_comm _ _)
  have h := q1 (Y := z) hc' hb (fun a ha haz => hcut a (he ▸ ha) haz)
    (he ▸ ht')
  change n.Pseudoperfect ↔ b.Pseudoperfect
  exact he.symm ▸ h

private theorem q4 {P : ℕ → Prop}
    (hP : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∃ f : ℕ → ℝ, q62 M f ∧
      (∀ n, 0 ≤ f n) ∧ (∀ n, f n ≤ 1) ∧
      ∀ᶠ N : ℕ in atTop, dist (q67 N (q68 P)) (q67 N f) ≤ ε) :
    ∃ d : ℝ, Tendsto (fun N => q67 N (q68 P)) atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M,hM,f,hmod,hlo,hhi,happ⟩ := hP (ε/6) (by positivity)
  have hf := q28 hM hmod hlo hhi
  have hnear := (Metric.tendsto_nhds.mp hf) (ε/6) (by positivity)
  have hall : ∀ᶠ N : ℕ in atTop, dist (q67 N (q68 P)) (q67 M f) ≤ ε/3 := by
    filter_upwards [happ, hnear] with N hN hs
    have htri := dist_triangle (q67 N (q68 P)) (q67 N f) (q67 M f)
    linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp hall
  refine ⟨K, fun m hm n hn => ?_⟩
  have hm' := hK m hm
  have hn' := hK n hn
  have htri := dist_triangle_right (q67 m (q68 P)) (q67 n (q68 P)) (q67 M f)
  linarith

private def q46 (A r E L n : ℕ) : Prop :=
  ∃ j < L, q69 A r E j n ∧ (q65 A r E j n).Pseudoperfect

private theorem q24 {A r E : ℕ} (hr : 0 < r) (hE : 0 < E) (L : ℕ) :
    q62 (q58 (Nat.primesLE (q64 A r L)) E) (q68 (q46 A r E L)) := by
  apply q27
  intro a b hab
  have he (j : ℕ) (hj : j < L) : (q69 A r E j a ∧ (q65 A r E j a).Pseudoperfect) ↔
      (q69 A r E j b ∧ (q65 A r E j b).Pseudoperfect) := by
    have hset := q44 A r j hr
    have hL := q11 (q45 A r hr (Nat.succ_le_of_lt hj)) E
    have hprefix := q11 hset E
    have ha' := hab.of_dvd (hprefix.trans hL)
    have hb' := hab.of_dvd ((show q58 (q66 (q64 A r j) (q64 A r (j+1))) E ∣
      q58 (Nat.primesLE (q64 A r (j+1))) E from ⟨_, (q33 hset E).trans (mul_comm _ _)⟩).trans hL)
    have hm : q65 A r E j a = q65 A r E j b := q42 _ _ _ ha'
    have ht : gap (q66 (q64 A r j) (q64 A r (j+1))) a ↔
        gap (q66 (q64 A r j) (q64 A r (j+1))) b := by
      constructor <;> intro h p hp
      · exact fun hd => h p hp (by
          rw [Nat.dvd_iff_mod_eq_zero, (show a%p = b%p from hb'.of_dvd (q31 hp hE))]
          exact Nat.mod_eq_zero_of_dvd hd)
      · exact fun hd => h p hp (by
          rw [Nat.dvd_iff_mod_eq_zero, ← (show a%p = b%p from hb'.of_dvd (q31 hp hE))]
          exact Nat.mod_eq_zero_of_dvd hd)
    unfold q69
    rw [hm, ht]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, (he j hj).mp h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, (he j hj).mpr h⟩

private theorem q13 {A r j N : ℕ} (hA : 1 ≤ A) (hr : 0 < r) (hN : 0 < N) :
    q67 N (q68 (fun n => 1/((q64 A r j : ℝ)^r) ≤ q18 n (q64 A r (j+1)))) ≤ 1/(A : ℝ) := by
  let y := q64 A r j
  let w : ℝ := (y : ℝ)^r
  let z := q64 A r (j+1)
  let T := fun n => 1/w ≤ q18 n z
  have hyA : A ≤ y := q45 A r hr (Nat.zero_le _)
  have hypos : 0 < y := hA.trans hyA
  have hwy : (y : ℝ) ≤ w := by dsimp [w]; exact_mod_cast Nat.le_self_pow hr.ne' y
  have hw : 0 < w := (show 0 < (y : ℝ) by exact_mod_cast hypos).trans_le hwy
  have hz : 0 < z := by change 0 < (y^r)^4; positivity
  have hmarkov : (1/w)*q67 N (q68 T) ≤ 1/(z : ℝ) := by
    rw [← q19]
    refine (q50 N (fun n _ => ?_)).trans (q6 z N hz hN)
    classical
    by_cases h : T n
    · rwa [q68, if_pos h, mul_one]
    · simp only [q68, if_neg h, mul_zero]
      exact sum_nonneg fun a _ => by positivity
  have hnew : q67 N (q68 T) ≤ w/(z : ℝ) := by
    have hh : q67 N (q68 T) / w ≤ 1/(z : ℝ) := by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hmarkov
    exact ((div_le_iff₀ hw).mp hh).trans_eq (by ring)
  have hz' : (z : ℝ) = w^4 := by
    change (((y^r)^4 : ℕ) : ℝ) = w^4
    push_cast
    rfl
  have hA' : (A : ℝ) ≤ w := (by exact_mod_cast hyA : (A : ℝ) ≤ y).trans hwy
  have hw1 : 1 ≤ w := (by exact_mod_cast hA : (1 : ℝ) ≤ A).trans hA'
  refine hnew.trans ?_
  rw [hz']
  have hposA : 0 < (A : ℝ) := by exact_mod_cast hA
  apply (le_div_iff₀ hposA).mpr
  rw [div_mul_eq_mul_div, div_le_one₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hA' hw.le
  have h₂ : w^2 ≤ w^4 := pow_le_pow_right₀ hw1 (by decide)
  nlinarith

private theorem q35 {A r E L N : ℕ} (hA : 1 ≤ A) (hr : 0 < r)
    (hE : q64 A r L ≤ E) (hN : 0 < N) :
    dist (q67 N (q68 Nat.Pseudoperfect)) (q67 N (q68 (q46 A r E L))) ≤
      q67 N (q68 (q63 A r E L)) + 1/(N : ℝ) + (L : ℝ)/(A : ℝ) := by
  let T (j n : ℕ) : Prop :=
    1/((q64 A r j : ℝ)^r) ≤ q18 n (q64 A r (j+1))
  have hpoint (n : ℕ) :
      |q68 Nat.Pseudoperfect n - q68 (q46 A r E L) n| ≤
        q68 (q63 A r E L) n + q68 (· = 0) n + ∑ j ∈ range L, q68 (T j) n := by
    classical
    have hbasic : |q68 Nat.Pseudoperfect n - q68 (q46 A r E L) n| ≤ 1 :=
      abs_le.mpr ⟨by linarith [q36 Nat.Pseudoperfect n, q37 (q46 A r E L) n],
        by linarith [q37 Nat.Pseudoperfect n, q36 (q46 A r E L) n]⟩
    have hsum₀ : 0 ≤ ∑ j ∈ range L, q68 (T j) n := sum_nonneg fun j _ => q36 _ _
    by_cases hfail : q63 A r E L n
    · have hf : q68 (q63 A r E L) n = 1 := by simp only [q68, if_pos hfail]
      linarith [q36 (·=0) n]
    by_cases hn : n = 0
    · have hf : q68 (·=0) n = 1 := by simp only [q68, if_pos hn]
      linarith [q36 (q63 A r E L) n]
    by_cases htail : ∃ j < L, T j n
    · obtain ⟨j,hj,hj'⟩ := htail
      have h₁ := single_le_sum (f := fun j => q68 (T j) n) (fun j _ => q36 _ _)
        (mem_range.mpr hj)
      have hf : q68 (T j) n = 1 := by simp only [q68, if_pos hj']
      rw [hf] at h₁
      linarith [q36 (q63 A r E L) n, q36 (·=0) n]
    have hstable (j : ℕ) (hj : j < L) (hg : q69 A r E j n) :
        n.Pseudoperfect ↔ (q65 A r E j n).Pseudoperfect :=
      q23 (Nat.pos_of_ne_zero hn)
        ((q45 A r hr (Nat.succ_le_of_lt hj)).trans hE) hg
        (lt_of_not_ge (fun h => htail ⟨j,hj,h⟩))
    have he : n.Pseudoperfect ↔ q46 A r E L n := by
      constructor
      · intro hw
        have : ∃ j < L, q69 A r E j n := by
          by_contra! h
          exact hfail h
        obtain ⟨j,hj,hg⟩ := this
        exact ⟨j,hj,hg,(hstable j hj hg).mp hw⟩
      · rintro ⟨j,hj,hg,hw⟩
        exact (hstable j hj hg).mpr hw
    have hf : q68 Nat.Pseudoperfect n = q68 (q46 A r E L) n := by
      by_cases h : n.Pseudoperfect
      · simp only [q68, if_pos h, if_pos (he.mp h)]
      · simp only [q68, if_neg h, if_neg (fun ha => h (he.mpr ha))]
    rw [hf, sub_self, abs_zero]
    exact add_nonneg (add_nonneg (q36 _ _) (q36 _ _)) hsum₀
  have hsum : (∑ j ∈ range L, q67 N (q68 (T j))) ≤ (L : ℝ)/(A : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range L, (1 : ℝ)/(A : ℝ) := sum_le_sum fun j _ => q13 hA hr hN
      _ = _ := by simp [div_eq_mul_inv]
  have hzero : q67 N (q68 (·=0)) = 1/(N : ℝ) := by
    rw [q67]
    congr 1
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hN)]
    · simp [q68]
    · intro n _ hn
      simp [q68, hn]
  have hd : dist (q67 N (q68 Nat.Pseudoperfect)) (q67 N (q68 (q46 A r E L))) ≤
      q67 N (fun n => |q68 Nat.Pseudoperfect n - q68 (q46 A r E L) n|) := by
    rw [Real.dist_eq, ← q53, q67, q67, abs_div, abs_of_nonneg (by exact_mod_cast hN.le : (0 : ℝ) ≤ (N : ℝ))]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by exact_mod_cast hN.le : (0 : ℝ) ≤ (N : ℝ))
  exact hd.trans ((q50 N (fun n _ => hpoint n)).trans (by
    rw [q52, q52, q60, hzero]
    exact add_le_add_right hsum _))


private theorem q9 : ∃ d : ℝ, Tendsto (fun N => q67 N (q68 Nat.Pseudoperfect)) atTop (𝓝 d) := by
  apply q4
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (32/ε)
  have hr₀ : 0 < r := by
    by_contra! h
    have hrz : r=0 := by omega
    simp only [hrz, Nat.cast_zero] at hr
    exact (not_lt_of_ge (by positivity : 0 ≤ (32 : ℝ)/ε)) hr
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr₀
  have hr' : (4 : ℝ)/r ≤ ε/8 := by
    apply (div_le_iff₀ hrR).mpr
    have hh := (div_lt_iff₀ hε).mp hr
    linarith
  let ρ := Real.exp (-2*(4*(r : ℝ)+1))
  have hρ₀ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hg : Tendsto (fun k : ℕ => (1-ρ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hρ₁) (by linarith)
  obtain ⟨L,hL⟩ := ((tendsto_order.mp hg).2 _ (show (0 : ℝ) < ε/8 by positivity)).exists
  obtain ⟨a,ha⟩ := exists_nat_gt (4*(L : ℝ)/ε)
  let A := a+4
  have hA : 4 ≤ A := by dsimp [A]; omega
  have hA₀ : 0 < A := by omega
  have hA' : (L : ℝ)/(A : ℝ) ≤ ε/4 := by
    apply (div_le_iff₀ (by exact_mod_cast hA₀ : 0 < (A : ℝ))).mpr
    have ha' := (div_lt_iff₀ hε).mp ha
    dsimp [A]
    push_cast
    nlinarith
  let E := q64 A r L + 1
  have hE : 0 < E := by dsimp [E]; omega
  let M := q58 (Nat.primesLE (q64 A r L)) E
  have hM : 0 < M := q30 (fun _ hp => (Nat.mem_primesLE.mp hp).2) E
  let P := q46 A r E L
  refine ⟨M, hM, q68 P, q24 hr₀ hE L, q36 P, q37 P, ?_⟩
  let F := q68 (q63 A r E L)
  have hlim := q28 hM (q17 hr₀ hE L) (q36 _) (q37 _)
  have hμ : q67 M F < ε/2 := by
    have hprob := q8 hA hr₀ hE L
    change q67 M F ≤ 4/(r : ℝ)+(1-ρ)^L at hprob
    linarith
  have hfail : ∀ᶠ N : ℕ in atTop, q67 N F < ε/2 :=
    (tendsto_order.mp hlim).2 _ hμ
  have hnear : ∀ᶠ N : ℕ in atTop, (4 : ℝ)/ε ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℕ), hnear, hfail] with N hN hNbig hFN
  have hsmall : 1/(N : ℝ) ≤ ε/4 := by
    apply (div_le_iff₀ (by exact_mod_cast hN : 0 < (N : ℝ))).mpr
    have hh := (div_le_iff₀ hε).mp hNbig
    linarith
  have herror := q35 (show 1 ≤ A by omega) hr₀ (show q64 A r L ≤ E from Nat.le_succ _) hN
  change dist (q67 N (q68 Nat.Pseudoperfect)) (q67 N (q68 P)) ≤ _
  change dist (q67 N (q68 Nat.Pseudoperfect)) (q67 N (q68 P)) ≤ q67 N F + 1/(N : ℝ) + (L : ℝ)/(A : ℝ) at herror
  linarith

end PseudoperfectDensity

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H2 := by
  classical
  obtain ⟨d, hd⟩ := PseudoperfectDensity.q9
  refine ⟨d, ?_⟩
  rw [Set.HasDensity]
  convert hd using 1
  funext N
  rw [PseudoperfectDensity.q51, Nat.count_eq_card_filter_range]
  let A := (range N).filter Nat.Pseudoperfect
  have hset : (A : Set ℕ) = {n : ℕ | n.Pseudoperfect} ∩ Set.Iio N := by
    ext n
    simp [A, and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, ← hset,
    Set.ncard_coe_finset]
  congr 3
