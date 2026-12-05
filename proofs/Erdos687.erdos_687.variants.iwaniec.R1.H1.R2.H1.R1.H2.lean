import OMAReductions.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R2_H1_R1
import Mathlib
namespace Q
noncomputable section
section
open Finset hiding uIcc_of_le uIcc Icc Ico Ioc
open Real Set Filter Topology MeasureTheory intervalIntegral Asymptotics
lemma À{P:Prop}(h:P:=by grind):P:=h
lemma Á{P:Prop}(h:P:=by linarith):P:=h
lemma Â{P:Prop}(h:P:=by nlinarith):P:=h
lemma Ã{P:Prop}(h:P:=by positivity):P:=h
lemma Ä{P:Prop}(h:P:=by ring):P:=h
lemma Å{P:Prop}(h:P:=by field_simp;try ring):P:=h
lemma Æ{P:Prop}(h:P:=by omega):P:=h
lemma Ç{P:Prop}(h:P:=by norm_num):P:=h
lemma È{P:Prop}(h:P:=by simp):P:=h
lemma É{P:Prop}(h:P:=by push_cast;ring):P:=h
lemma Ê{P:Prop}(h:P:=by fun_prop):P:=h
lemma Ë{P:Prop}(h:P:=by gcongr):P:=h
lemma Ì{P:Prop}(h:P:=by decide):P:=h
lemma Í{P:Prop}(h:P:=by simp;grind):P:=h
lemma Î{P:Prop}(h:P:=by simp;ring):P:=h
lemma Ï{P:Prop}(h:P:=by push_cast;linarith):P:=h
lemma Ð{A B:Prop}(h:A)(p:A→B:=by intro a;exact_mod_cast a):B:=p h
lemma Ñ{A B:Prop}(h:A)(p:A→B:=by intro _;linarith):B:=p h
lemma Ò{A B C:Prop}(a:A)(b:B)(p:A→B→C:=by intro _ _;linarith):C:=p a b
lemma Ó{A B:Prop}(h:A)(p:A→B:=by intro _;nlinarith):B:=p h
lemma Õ{A B:Prop}(h:A)(p:A→B:=by intro _;push_cast;linarith):B:=p h
abbrev Ø:=@mul_le_mul_of_nonneg_left
abbrev Ú:=@mul_le_mul_of_nonneg_right
abbrev Û:=@le_trans
abbrev ß:=@div_le_div_of_nonneg_right
abbrev ä:=@continuous_sub_right
abbrev å:=@le_of_le_of_eq
abbrev æ:=@ContinuousOn.intervalIntegrable
abbrev è:=@continuous_const
abbrev é:=@log_le_sub_one_of_pos
abbrev ê:=@integral_congr
abbrev ë:=@mem_filter
abbrev ì:=@log_le_log
abbrev í:=@eventually_ge_atTop
abbrev î:=@continuousOn_const
abbrev ï:=@max_eq_left
abbrev ð:=@le_max_right
abbrev ò:=@Nat.primeFactors
abbrev ö:=@le_of_eq_of_le
abbrev ø:=@le_rfl
abbrev ü:=@div_le_iff₀
abbrev þ:=@mul_nonneg
abbrev ÿ:=@le_div_iff₀
abbrev Ā:=@uIcc_of_le
abbrev Ă:=@HasDerivAt.congr_deriv
abbrev ă:=@integral_mono_on
abbrev ą:=@hasDerivAt_id'
abbrev Ć:=@integral_eq_sub_of_hasDerivAt
abbrev ć:=@Continuous.continuousOn
abbrev ĉ:=@intervalIntegral.integral_const_mul
abbrev Ċ:=@Nat.prod_primeFactors_of_squarefree
abbrev Č:=@log_pos
abbrev Ď:=@exp_pos
abbrev ď:=@sum_congr
abbrev đ:=@sum_le_sum_of_subset_of_nonneg
abbrev Ē:=@div_nonneg
abbrev ē:=@le_max_left
abbrev Ĕ:=@continuousOn_id
abbrev Ė:=@log_nonneg
abbrev ę:=@max_eq_right
abbrev ě:=@le_total
abbrev Ĝ:=@Nat.cast_nonneg
abbrev Ģ:=@Nat.factorial
abbrev ģ:=@exp_le_exp
abbrev Ħ:=@exp_add
abbrev Ī:=@tendsto_log_atTop
abbrev ī:=@HasDerivAt.congr_of_eventuallyEq
abbrev Ĭ:=@sum_le_sum
abbrev İ:=@rpow_pos_of_pos
abbrev ķ:=@mul_le_mul
abbrev ĸ:=@div_eq_mul_inv
abbrev Ĺ:=@continuous_id
abbrev ĺ:=@Nat.cast_nonneg
abbrev ļ:=@Finset.powerset
abbrev Ľ:=@pow_le_pow_left₀
abbrev Ł:=@continuousAt_const
abbrev Ŋ:=@div_le_div_iff₀
abbrev Ŏ:=@div_mul_eq_mul_div
abbrev ŏ:=@summable_geometric_of_lt_one
abbrev œ:=@add_one_le_exp
abbrev ŕ:=@measurableSet_Ioi
abbrev ŗ:=@add_le_add
abbrev ř:=@integral_add_adjacent_intervals
abbrev ś:=@log_mul
abbrev Ŝ:=@eventually_atTop
abbrev ş:=@Continuous.continuousAt
abbrev Š:=@sum_filter
abbrev š:=@norm_of_nonneg
abbrev Ţ:=@one_div_le_one_div_of_le
abbrev ţ:=@sub_pos
abbrev Ť:=@log_div
abbrev ť:=@exp_log
abbrev Ŧ:=@Nat.not_even_iff_odd
abbrev Ũ:=@sum_filter_add_sum_filter_not
abbrev ũ:=@rpow_def_of_pos
abbrev Ů:=@mul_lt_mul_of_pos_right
abbrev ű:=@Nat.mem_primesBelow
abbrev ŵ:=@mul_lt_mul_of_pos_left
abbrev Ŷ:=@lt_of_lt_of_le
abbrev Ź:=@continuousOn_of_forall_continuousAt
abbrev Α:=@sub_nonneg
abbrev Δ:=@nonneg_of_mul_nonneg_left
abbrev Ε:=@div_le_div_of_nonneg_left
abbrev Ζ:=@mul_assoc
abbrev Η:=@exp_one_lt_d9
abbrev ζ:=@eventually_gt_atTop
abbrev η:=@Finset.mem_sdiff
abbrev ι:=@abs_nonneg
abbrev ς:=@integral_lt_integral_of_continuousOn_of_le_of_exists_lt
abbrev χ:=@mul_nonpos_of_nonneg_of_nonpos
abbrev ύ:=@abs_le
abbrev ώ:=@continuousAt_id
abbrev ϙ:=@Nat.Prime
abbrev ϝ:=@tendsto_of_tendsto_of_tendsto_of_le_of_le
abbrev Ϟ:=@min_eq_left
abbrev ϟ:=@Nat.le_ceil
abbrev Ϣ:=@rpow_le_rpow_of_exponent_le
abbrev ϣ:=@two_pos
abbrev Ϥ:=@one_pos
abbrev ϥ:=@div_pos
abbrev Ϩ:=@mul_comm
abbrev ϩ:=@integral_of_le
abbrev ϲ:=@log_two_lt_d9
abbrev ϳ:=@log_two_gt_d9
abbrev ϴ:=@div_le_one
abbrev Ϲ:=@pow_ne_zero
abbrev Ϻ:=@intervalIntegrable_const
abbrev ἁ:=@tendsto_const_nhds
abbrev ἂ:=@Bool.false_eq_true
abbrev Ἁ:=@min_le_right
abbrev Ἂ:=@Ioi_mem_nhds
abbrev ἒ:=@mul_div_assoc'
abbrev ἓ:=@hasDerivAt_log
abbrev ἔ:=@le_log_iff_exp_le
abbrev ἕ:=@sq_nonneg
abbrev Ἐ:=@sum_nonneg
abbrev Ἑ:=@le_or_gt
abbrev ἤ:=@intervalIntegral.integral_const
abbrev ἥ:=@inv_lt_one_of_one_lt₀
abbrev ἦ:=@continuousOn_log
abbrev ἧ:=@log_pow
abbrev Ἠ:=@div_le_self
abbrev Ἦ:=@Nat.lt_floor_add_one
abbrev ἴ:=@intervalIntegral.integral_neg
abbrev ἵ:=@sum_neg_distrib
abbrev ἶ:=@div_mul_cancel₀
abbrev ἷ:=@Nat.lt_succ_iff
abbrev Ἰ:=@Nat.even_or_odd
abbrev Ἴ:=@rpow_natCast
abbrev Ἵ:=@Nat.cast_one
abbrev Ἶ:=@neg_mul
abbrev ὇:=@sub_eq_add_neg
abbrev ὎:=@antitoneOn_of_deriv_nonpos
abbrev ὏:=@two_ne_zero
abbrev ὐ:=@sum_eq_zero
abbrev ὑ:=@div_lt_iff₀
abbrev ὓ:=@sub_zero
abbrev ὔ:=@Nat.floor_natCast
abbrev ὕ:=@mul_self_sqrt
abbrev ὖ:=@filter_subset
abbrev ὗ:=@mul_pos
abbrev Ὡ:=@Nat.ceil_natCast
abbrev Ὢ:=@max_le_max
abbrev Ὧ:=@rpow_le_rpow
abbrev ὰ:=@min_eq_right
abbrev ὴ:=@mul_le_of_le_one_right
abbrev ή:=@le_mul_of_one_le_right
abbrev ὶ:=@sum_sub_distrib
abbrev ί:=@sum_add_distrib
abbrev ὸ:=@div_div_cancel₀
abbrev ό:=@le_trans
abbrev ᾃ:=@setIntegral_congr_fun
abbrev ᾄ:=@inv_le_one_of_one_le₀
abbrev ᾅ:=@card_insert_of_notMem
abbrev ᾆ:=@Nat.primeFactors_prod
abbrev ᾇ:=@zero_le_one
abbrev ᾈ:=@mul_ne_zero
abbrev ᾉ:=@le_antisymm
abbrev ᾊ:=@Nat.cast_lt
abbrev ᾋ:=@inv_anti₀
abbrev ᾔ:=@sum_range_succ
abbrev ᾕ:=@Bool.not_false
abbrev ᾘ:=@tendsto_pow_mul_exp_neg_atTop_nhds_zero
abbrev ᾙ:=@integral_tsum_of_summable_integral_norm
abbrev ᾚ:=@Nat.primeFactors_one
abbrev ᾛ:=@Nat.mem_primeFactors
abbrev ᾜ:=@antitoneOn_of_hasDerivWithinAt_nonpos
abbrev ᾝ:=@mul_div_assoc
abbrev ᾞ:=@abs_of_nonneg
abbrev ᾟ:=@Bool.not_true
abbrev ᾠ:=@mem_ofPred_eq
abbrev ᾡ:=@tsum_congr
abbrev ᾢ:=@neg_nonpos
abbrev ᾣ:=@abs_of_pos
abbrev ᾤ:=@sum_div
abbrev ᾥ:=@one_mul
abbrev ᾬ:=@zero_div
abbrev ᾭ:=@not_lt
abbrev ᾮ:=@max_le
abbrev ᾯ:=@le_of_lt
abbrev ᾰ:=@ite_true
abbrev ᾱ:=@add_zero
abbrev ᾲ:=@tendsto_rpow_atTop
abbrev ᾳ:=@eventually_le_nhds
abbrev Ᾱ:=@interior_Ici
abbrev Ὰ:=@interior_Icc
abbrev Ά:=@filter_congr
abbrev ᾼ:=@Nat.floor_le
abbrev ᾿:=@Finset.Ico_add_one_add_one_eq_Ioc
abbrev ῀:=@pow_le_pow_right₀
abbrev ῅:=@intervalIntegral.integral_nonneg
abbrev ῆ:=@Nat.le_floor_iff
abbrev ῇ:=@sqrt_nonneg
end

section
open Real Finset
def Ý (z : ℝ) : Finset ℕ := Nat.primesBelow ⌈z⌉₊
def Ę (s : ℝ) : ℝ := 3 * log (3 / (s - 1)) + s - 4
def Ą (i : ℕ) : ℝ := if Even i then 2 else 3
def ĵ (h : ℝ → ℝ) (t : ℝ) : ℝ := h (t - 1) / max (t - 1) 1
def g : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, s => Ę (max 2 (min s 4))
  | n + 3, s => ∫ t in max s (Ą (n + 3))..((n : ℝ) + 5), ĵ (g (n + 2)) t
def Ĥ (s : ℝ) : ℝ := ∑' n : ℕ, g (2 * n + 2) s
def Ķ (s : ℝ) : ℝ := ∑' n : ℕ, g (2 * n + 3) s
def ὘ (k y₀ y : ℝ → ℝ) (s : ℝ) : ℝ :=
  y₀ (min s 3) + ∫ x in (3 : ℝ)..max s 3, k x * y (x - 1)
def Ὀ (k y₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => y₀
  | n + 1 => ὘ k y₀ (Ὀ k y₀ n)
def Ἃ (k y₀ : ℝ → ℝ) (s : ℝ) : ℝ := Ὀ k y₀ ⌈s⌉₊ s
def ϕ (x : ℝ) : ℝ := max x 3 / (max x 3 - 1) ^ 2
def Ϗ (s : ℝ) : ℝ := 1 / (max s 2 - 1) - log (max s 2 - 1)
def ñ : ℝ → ℝ := Ἃ (fun x => -ϕ x) (fun s => 2 + Ϗ s)
end
section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
def R (z : ℝ) : ℝ := ∏ p ∈ Ý z, (1 - (p : ℝ)⁻¹)
lemma ó {z : ℝ} {p : ℕ} : p ∈ Ý z ↔ p.Prime ∧ (p : ℝ) < z := by
  simp [Ý, ű, Nat.lt_ceil, and_comm]
lemma ᾽ (z : ℝ) : 0 ≤ R z :=
  prod_nonneg fun p hp ↦ Α.2 <| ᾄ <| by exact_mod_cast (ó.1 hp).1.one_lt.le
lemma ῰c (z : ℝ) : 0 < R z :=
  prod_pos fun p hp ↦ ţ.2 <| ἥ <| by exact_mod_cast (ó.1 hp).1.one_lt
variable {z : ℝ} {p d : ℕ}
lemma Ü (a : p ∈ Ý z) : p.Prime := (ó.1 a).1
lemma ė (a : p ∈ Ý z) : (p : ℝ) < z := (ó.1 a).2
lemma Ś (a : p ∈ Ý z) : Ý p ⊆ Ý z := fun _ hq ↦
  ó.2 ⟨(ó.1 hq).1, (ó.1 hq).2.trans (ė a)⟩
lemma υ : p ∉ Ý p := by simp [ó]
lemma Ἒ (a : p ∈ Ý z) : (Ý z).filter (· < p) = Ý p := by
  ext q; simp only [ë, ó, ᾊ]
  exact ⟨fun ⟨⟨h, _⟩, hq⟩ ↦ ⟨h, hq⟩, fun ⟨h, hq⟩ ↦ ⟨⟨h, (ᾊ.2 hq).trans (ė a)⟩, hq⟩⟩
lemma Ϡ {P : ℝ → Prop} (h : ∀ z, (∀ p ∈ Ý z, P p) → P z) (z : ℝ) : P z := by
  suffices ∀ n : ℕ, ∀ z : ℝ, ⌈z⌉₊ = n → P z from this _ z rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih => rintro z rfl; exact h z fun p hp ↦ ih p (by simpa using Nat.lt_of_mem_primesBelow hp) p È
lemma ῰h (z : ℝ) : R z = 1 - ∑ p ∈ Ý z, R p / p := by
  rw [R, prod_one_sub_ordered]; congr 1
  exact ď rfl fun p hp ↦ by rw [Ἒ hp, R, div_eq_inv_mul]
def Þ (lower : Bool) (y z : ℝ) : Finset ℕ :=
  (Ý z).filter fun p ↦ lower = true ∨ (p : ℝ) ^ 3 < y
def ç (lower : Bool) (y z : ℝ) : Finset ℕ :=
  insert 1 ((Þ lower y z).attach.biUnion fun p ↦ (ç (!lower) (y / p.1) p.1).image (p.1 * ·))
termination_by ⌈z⌉₊
decreasing_by rw [Ὡ]; exact Nat.lt_of_mem_primesBelow (ë.1 p.2).1
variable {lower : Bool} {y : ℝ}
lemma Ĳ : p ∈ Þ lower y z ↔ p ∈ Ý z ∧ (lower = true ∨ (p : ℝ) ^ 3 < y) := ë
@[simp] lemma Ų : Þ true y z = Ý z := by simp [Þ]
lemma à : Þ lower y z ⊆ Ý z := ὖ _ _
lemma Ἡ : d ∈ ç lower y z ↔
    d = 1 ∨ ∃ p ∈ Þ lower y z, ∃ e ∈ ç (!lower) (y / p) p, d = p * e := by
  rw [ç]; simp [eq_comm (a := d)]
lemma ῰d (j : d ∈ ç lower y z) : Squarefree d ∧ d.primeFactors ⊆ Ý z := by
  induction z using Ϡ generalizing lower y d with
  | h z ih =>
    rcases Ἡ.1 j with rfl | ⟨p, hp, e, he, rfl⟩
    · simp
    let b := à hp; let a := Ü b
    obtain ⟨c, f⟩ := ih p b he
    let g := fun h ↦ υ (f (ᾛ.2 ⟨a, h, c.ne_zero⟩))
    refine ⟨Nat.squarefree_mul_iff.2 ⟨(Nat.Prime.coprime_iff_not_dvd a).2 g, a.squarefree, c⟩, ?_⟩
    rw [Nat.primeFactors_mul a.ne_zero c.ne_zero, a.primeFactors]
    exact union_subset (singleton_subset_iff.2 b) (Û f (Ś b))
lemma ċ (a : d ∈ ç lower y z) : Squarefree d := (῰d a).1
lemma õ (a : d ∈ ç lower y z) : d.primeFactors ⊆ Ý z := (῰d a).2
lemma Ř (a : d ∈ ç lower y z) : 0 < d := Nat.pos_of_ne_zero (῰d a).1.ne_zero
lemma Ϫ (b : p.Prime) (a : d ∈ ç lower y p) : p.Coprime d :=
  (Nat.Prime.coprime_iff_not_dvd b).2 fun h ↦ lt_irrefl (p : ℝ) <|
    ė <| õ a <| ᾛ.2 ⟨b, h, (Ř a).ne'⟩
lemma ϐ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : Bool) (y z : ℝ) :
    ∑ d ∈ ç a y z, f d = f 1 + ∑ p ∈ Þ a y z, ∑ d ∈ ç (!a) (y / p) p, f (p * d) := by
  let g : 1 ∉ (Þ a y z).biUnion fun p ↦ (ç (!a) (y / p) p).image (p * ·) := by
    simp only [mem_biUnion, mem_image, not_exists, not_and]
    exact fun p hp _ _ h ↦ (Ü (à hp)).one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h)
  let b : (Þ a y z : Set ℕ).PairwiseDisjoint fun p ↦ (ç (!a) (y / p) p).image (p * ·) := fun p hp q hq hpq ↦ by
    rw [Function.onFun, disjoint_left]; simp only [mem_image, not_exists, not_and]; rintro _ ⟨d, hd, rfl⟩ e he hde
    let c : ∀ {p q d e : ℕ}, (ϙ p) → (ϙ q) → p ≠ q → e ∈ ç (!a) (y / q) q → q * e = p * d → (p : ℝ) < q := fun {p q d e} hp hq hpq he h ↦
      ((Nat.Prime.dvd_mul hp).1 (h ▸ dvd_mul_right p d)).elim (fun h' ↦ absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 h') hpq) fun h' ↦
        ė <| õ he <| ᾛ.2 ⟨hp, h', (Ř he).ne'⟩
    exact lt_asymm (c (Ü (à hp)) (Ü (à hq)) hpq he hde)
      (c (Ü (à hq)) (Ü (à hp)) hpq.symm hd hde.symm)
  rw [show ç a y z = insert 1 ((Þ a y z).biUnion fun p ↦ (ç (!a) (y / p) p).image (p * ·)) by rw [ç]; ext; simp,
    sum_insert g, sum_biUnion b]
  exact congrArg _ <| ď rfl fun p hp ↦ sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left (Ü (à hp)).pos h
lemma ĩ (a : p.Prime) (b : d ∈ ç lower y p) :
    #(p * d).primeFactors = #d.primeFactors + 1 := by
  rw [Nat.primeFactors_mul a.ne_zero (Ř b).ne', a.primeFactors, singleton_union, ᾅ]
  exact fun h ↦ ((Nat.Prime.coprime_iff_not_dvd a).1 (Ϫ a b)) (Nat.dvd_of_mem_primeFactors h)
lemma ἠ (a : Bool) (y z : ℝ) :
    #((ç a y z).filter fun d ↦ #d.primeFactors ≤ 0) = 1 := by
  rw [card_eq_one]; refine ⟨1, ?_⟩; ext d; simp
  exact ⟨fun ⟨hd, h⟩ ↦ h.resolve_left (Ř hd).ne', fun h ↦ ⟨h ▸ Ἡ.2 (Or.inl rfl), Or.inr h⟩⟩
lemma ϊ (n : ℕ) (a : Bool) (y z : ℝ) :
    #((ç a y z).filter fun d ↦ #d.primeFactors ≤ n + 1) =
      1 + ∑ p ∈ Þ a y z, #((ç (!a) (y / p) p).filter fun d ↦ #d.primeFactors ≤ n) := by
  simp only [card_filter]; rw [ϐ]; simp only [ᾚ, card_empty, zero_le, ᾰ]; congr 1
  exact ď rfl fun p hp ↦ ď rfl fun d hd ↦ by
    rw [ĩ (Ü (à hp)) hd]; simp
def Ğ (lower : Bool) (y z : ℝ) : ℝ := ∑ d ∈ ç lower y z, (μ d : ℝ) / d
def ū : Bool → ℕ → ℝ → ℝ → ℝ
  | _, 0, _, _ => 0
  | true, r + 1, y, z => ∑ p ∈ Ý z, ū false r (y / p) p / p
  | false, r + 1, y, z => ∑ p ∈ Þ false y z, ū true r (y / p) p / p +
      ∑ p ∈ (Ý z).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < y), R p / p
@[simp] lemma ῰e (a : Bool) (y z : ℝ) : ū a 0 y z = 0 := by cases a <;> rfl
lemma ŷ (r : ℕ) (y z : ℝ) : ū true (r + 1) y z = ∑ p ∈ Ý z, ū false r (y / p) p / p := rfl
lemma ů (r : ℕ) (y z : ℝ) :
    ū false (r + 1) y z = ∑ p ∈ Þ false y z, ū true r (y / p) p / p +
      ∑ p ∈ (Ý z).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < y), R p / p := rfl
lemma ῁ (a : Bool) (r : ℕ) (y z : ℝ) : 0 ≤ ū a r y z := by
  induction r generalizing a y z with
  | zero => simp
  | succ r ih =>
    cases a
    · exact add_nonneg (Ἐ fun _ _ ↦ Ē (ih _ _ _) (ĺ _)) (Ἐ fun _ _ ↦ Ē (᾽ _) (ĺ _))
    · exact Ἐ fun _ _ ↦ Ē (ih _ _ _) (ĺ _)
lemma ὤ {r : ℕ} (f : #(Ý z) < r) (y : ℝ) :
    ū true r y z = R z - Ğ true y z ∧ ū false r y z = Ğ false y z - R z := by
  let a : ∀ (l : Bool) (y z : ℝ), Ğ l y z = 1 - ∑ p ∈ Þ l y z, Ğ (!l) (y / p) p / p := fun l y z ↦ by
    rw [Ğ, ϐ, ὇, ← ἵ]; simp only [moebius_apply_one, Int.cast_one, Ἵ, div_one]; congr 1
    refine ď rfl fun p hp ↦ ?_; let c := Ü (à hp)
    rw [Ğ, ᾤ, ← ἵ]
    exact ď rfl fun d hd ↦ by rw [isMultiplicative_moebius.map_mul_of_coprime (Ϫ c hd), moebius_apply_prime c, neg_one_mul]; exact É
  induction r generalizing y z with
  | zero => simp at f
  | succ r ih =>
    let b := fun p (hp : p ∈ Ý z) y ↦ ih ((card_lt_card (ssubset_of_subset_of_ne (Ś hp) fun h ↦ υ (h ▸ hp))).trans_le (ἷ.1 f)) y
    refine ⟨?_, ?_⟩
    · rw [ŷ, a, ῰h z, Ų]; simp only [ᾟ, sub_sub_sub_cancel_left, ← ὶ]
      exact ď rfl fun p hp ↦ by rw [(b p hp _).2, sub_div]
    · have e : Þ false y z = (Ý z).filter fun p : ℕ ↦ (p : ℝ) ^ 3 < y := by simp [Þ]
      rw [ů, a, ῰h z, e, ← Ũ (Ý z) (fun p ↦ (p : ℝ) ^ 3 < y) (fun p ↦ R p / p)]
      simp only [ᾕ, ← e]
      rw [show ∑ p ∈ Þ false y z, ū true r (y / p) p / p = ∑ p ∈ Þ false y z, R p / p - ∑ p ∈ Þ false y z, Ğ true (y / p) p / p by
        rw [← ὶ]; exact ď rfl fun p hp ↦ by rw [(b p (à hp) _).1, sub_div]]; ring
lemma Ὣ {S : Finset ℕ} (l : ∀ q ∈ S, q.Prime) (a : #S = #(Ý z)) :
    ∃ e : ℕ → ℕ, Set.BijOn e (Ý z) S ∧ ∀ p ∈ Ý z, p ≤ e p := by
  classical
  set T := Ý z; let b := T.orderIsoOfFin rfl; let f := S.orderIsoOfFin a
  refine ⟨fun p ↦ if hp : p ∈ T then (f (b.symm ⟨p, hp⟩) : ℕ) else p,
    ⟨fun p hp ↦ by simp only [mem_coe] at hp ⊢; simp [hp],
     fun p hp q hq h ↦ by simp only [mem_coe] at hp hq; simp only [hp, hq, dite_true] at h; exact congrArg Subtype.val (b.symm.injective (f.injective (Subtype.ext h))),
     fun q hq ↦ by simp only [mem_coe] at hq; exact ⟨b (f.symm ⟨q, hq⟩), (b _).2, by simp⟩⟩, fun p hp ↦ ?_⟩
  simp only [hp, dite_true]; set i := b.symm ⟨p, hp⟩
  rw [show p = T.orderEmbOfFin rfl i by rw [← coe_orderIsoOfFin_apply]; simp [i, b], coe_orderIsoOfFin_apply]
  by_contra h; push Not at h
  have d : (Iic i).map (S.orderEmbOfFin a).toEmbedding ⊆ (Iio i).map (T.orderEmbOfFin rfl).toEmbedding := fun u hu ↦ by
    obtain ⟨j, m, rfl⟩ := mem_map.1 hu
    have c := lt_of_le_of_lt ((S.orderEmbOfFin a).monotone (mem_Iic.1 m)) h
    obtain ⟨k, g⟩ : S.orderEmbOfFin a j ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact ó.2 ⟨l _ (S.orderEmbOfFin_mem a j), (ᾊ.2 c).trans (ė (T.orderEmbOfFin_mem rfl i))⟩
    exact mem_map.2 ⟨k, mem_Iio.2 ((T.orderEmbOfFin rfl).lt_iff_lt.1 (g.symm ▸ c)), g⟩
  have := card_le_card d; simp at this
lemma ᾴ (y : ℝ) {S : Finset ℕ} (Ῐ : ∀ q ∈ S, q.Prime) (f : #S = #(Ý z)) (x : ℤ) (X : ℕ) :
    (X : ℝ) * (∏ q ∈ S, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z) - #(ç true y z) ≤
      #((range X).filter fun k : ℕ ↦ ∀ q ∈ S, ¬ (q : ℤ) ∣ x + k) := by
  obtain ⟨e, ῌ, Έ⟩ := Ὣ Ῐ f
  set T := Ý z
  set w : Finset ℕ → ℝ := fun A ↦ if ∏ p ∈ A, p ∈ ç true y z then (μ (∏ p ∈ A, p) : ℝ) else 0
  set n : Finset ℕ → ℕ := fun A ↦ ∏ p ∈ A, e p
  let N : ∀ p ∈ T, e p ∈ S := fun p hp ↦ ῌ.mapsTo hp
  let P : ∀ p ∈ T, (ϙ (e p)) := fun p hp ↦ Ῐ _ (N p hp)
  let b : ∀ G : ℕ → ℝ, ∑ d ∈ ç true y z, G d = ∑ A ∈ (ļ T), if ∏ p ∈ A, p ∈ ç true y z then G (∏ p ∈ A, p) else 0 := fun G ↦ by
    rw [← Š]
    exact sum_nbij' Nat.primeFactors (fun A ↦ ∏ p ∈ A, p)
      (fun d o ↦ ë.2 ⟨mem_powerset.2 (õ o), by rwa [Ċ (ċ o)]⟩)
      (fun _ hA ↦ (ë.1 hA).2) (fun d o ↦ Ċ (ċ o))
      (fun _ hA ↦ ᾆ fun p hp ↦ Ü (mem_powerset.1 (ë.1 hA).1 hp))
      fun d o ↦ by rw [Ċ (ċ o)]
  let ΐ : ∀ (y z : ℝ) (m : ℕ),
      (∑ d ∈ (ç true y z).filter (· ∣ m), μ d) ≤ (if ∀ p ∈ Ý z, ¬ p ∣ m then 1 else 0) ∧
      (if ∀ p ∈ Ý z, ¬ p ∣ m then 1 else 0) ≤ (∑ d ∈ (ç false y z).filter (· ∣ m), μ d) := fun y z m ↦ by
    set L : ℝ → ℤ := fun z ↦ if ∀ p ∈ Ý z, ¬ p ∣ m then 1 else 0
    let ῔ : ∀ z, L z = 1 - ∑ p ∈ (Ý z).filter (· ∣ m), L p := fun z ↦ by
      set F := (Ý z).filter (· ∣ m)
      rcases F.eq_empty_or_nonempty with Ὲ | Ὲ
      · rw [Ὲ, sum_empty, ὓ]; exact if_pos fun p hp D ↦ by have : p ∈ F := ë.2 ⟨hp, D⟩; simp [Ὲ] at this
      set ῕ := F.min' Ὲ; let s := F.min'_mem Ὲ
      let ῞ : ∑ p ∈ F, L p = ∑ p ∈ F, if p = ῕ then 1 else 0 := ď rfl fun p hp ↦ by
        simp [L]; congr 1; apply propext; refine ⟨fun h ↦ ᾉ (by by_contra hlt; exact h ῕ (ó.2 ⟨Ü (ë.1 s).1, by exact_mod_cast not_le.1 hlt⟩) (ë.1 s).2) (F.min'_le p hp), ?_⟩
        rintro rfl q j ῖ; exact absurd (F.min'_le q (ë.2 ⟨Ś (ë.1 hp).1 j, ῖ⟩)) (not_le.2 (Ð (ė j)))
      rw [῞, sum_ite_eq' F ῕, if_pos s]; exact if_neg fun h ↦ h ῕ (ë.1 s).1 (ë.1 s).2
    let ῍ : ∀ (l : Bool) (y z : ℝ), ∑ d ∈ (ç l y z).filter (· ∣ m), μ d =
        1 - ∑ p ∈ (Þ l y z).filter (· ∣ m), ∑ d ∈ (ç (!l) (y / p) p).filter (· ∣ m), μ d := fun l y z ↦ by
      rw [Š, ϐ, Š, ὇, ← ἵ]; simp only [one_dvd, ᾰ, moebius_apply_one]; congr 1
      refine ď rfl fun p hp ↦ ?_; let W := Ü (à hp)
      split_ifs with D
      · rw [Š, ← ἵ]
        refine ď rfl fun d o ↦ ?_
        rw [isMultiplicative_moebius.map_mul_of_coprime (Ϫ W o), moebius_apply_prime W, neg_one_mul]
        simp only [show (p * d ∣ m ↔ d ∣ m) from ⟨fun h ↦ (dvd_mul_left d p).trans h, fun h ↦ Nat.Coprime.mul_dvd_of_dvd_of_dvd (Ϫ W o) D h⟩]
        split_ifs <;> simp
      · exact ὐ fun d _ ↦ if_neg fun h ↦ D ((dvd_mul_right p d).trans h)
    change _ ≤ L z ∧ L z ≤ _
    induction z using Ϡ generalizing y with
    | h z ih =>
      exact ⟨by rw [῍, ῔, Ų]; exact sub_le_sub_left (Ĭ fun p hp ↦ (ih p (ë.1 hp).1 (y / p)).2) _,
        by rw [῍, ῔]; exact sub_le_sub_left (Û (Ĭ fun p hp ↦ (ih p (à (ë.1 hp).1) (y / p)).1)
          (đ (filter_subset_filter _ à) fun _ _ _ ↦ by dsimp [L]; split_ifs <;> omega)) _⟩
  let ῎ : ∀ {B : Finset ℕ}, B ⊆ T → (ļ B) = (ļ T).filter (· ⊆ B) := fun hB ↦ by
    ext A; simp only [mem_powerset, ë]; exact ⟨fun h ↦ ⟨Û h hB, h⟩, fun h ↦ h.2⟩
  let C : ∀ {B : Finset ℕ}, B ⊆ T → ∑ A ∈ (ļ B), w A ≤ if B = ∅ then 1 else 0 := fun {B} hB ↦ by
    let ῐ : ∀ p ∈ B, (ϙ p) := fun p hp ↦ Ü (hB hp)
    let Q : ∑ A ∈ (ļ B), w A = ((∑ d ∈ (ç true y z).filter (· ∣ ∏ p ∈ B, p), μ d : ℤ) : ℝ) := by
      rw [῎ hB, Š, Š, Int.cast_sum, b]
      refine ď rfl fun A hA ↦ ?_
      let ῑ : (∏ p ∈ A, p ∣ ∏ p ∈ B, p) ↔ A ⊆ B := ⟨fun h ↦ by
        have := Nat.primeFactors_mono h (prod_ne_zero_iff.2 fun p hp ↦ (ῐ p hp).ne_zero)
        rwa [ᾆ fun p hp ↦ Ü (mem_powerset.1 hA hp), ᾆ ῐ] at this, prod_dvd_prod_of_subset _ _ _⟩
      dsimp [w]; simp only [ῑ]; split_ifs <;> simp
    let ῒ : (∀ p ∈ Ý z, ¬ p ∣ ∏ q ∈ B, q) ↔ B = ∅ := ⟨fun h ↦ eq_empty_of_forall_notMem fun q j ↦ h q (hB j) (dvd_prod_of_mem _ j),
      fun h p hp Q ↦ by subst h; exact (Ü hp).one_lt.ne' (Nat.dvd_one.1 (by simpa using Q))⟩
    rw [Q]; let Ῑ := (ΐ y z (∏ p ∈ B, p)).1; simp [ῒ] at Ῑ; exact Ð (Ῑ)
  have hb : ∑ A ∈ (ļ T), w A * #((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) ≤ #((range X).filter fun k : ℕ ↦ ∀ q ∈ S, ¬ (q : ℤ) ∣ x + k) := by
    simp_rw [natCast_card_filter, mul_sum]; rw [sum_comm]; refine Ĭ fun k _ ↦ ?_
    set B := T.filter fun p ↦ (e p : ℤ) ∣ x + k
    let Q : ∀ A ∈ (ļ T), ((n A : ℤ) ∣ x + k ↔ A ⊆ B) := fun A hA ↦ by
      rw [mem_powerset] at hA
      refine ⟨fun h p hp ↦ ë.2 ⟨hA hp, (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ hp)).trans h⟩, fun h ↦ ?_⟩
      simp [n, Nat.cast_prod]
      exact prod_dvd_of_coprime (fun p hp q j hpq ↦ Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (P p (hA hp)) (P q (hA j))).2 fun Y ↦ hpq (ῌ.injOn (hA hp) (hA j) Y))) fun p hp ↦ (ë.1 (h hp)).2
    let ῒ : B = ∅ ↔ ∀ q ∈ S, ¬ (q : ℤ) ∣ x + k := by
      rw [filter_eq_empty_iff]; exact ⟨fun h q j hqk ↦ let ⟨p, hp, hpe⟩ := ῌ.surjOn j; h hp (hpe ▸ hqk), fun h p hp ↦ h _ (N p hp)⟩
    simp only [← ῒ]; refine Û (le_of_eq ?_) (C (ὖ _ _))
    rw [῎ (ὖ _ _), Š]; exact ď rfl fun A hA ↦ by simp only [Q A hA]; split_ifs <;> simp
  have Ί : ∀ A ∈ (ļ T), w A * X / n A - |w A| ≤ w A * #((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) := fun A hA ↦ by
    let o := prod_pos fun p hp ↦ (P p (mem_powerset.1 hA hp)).pos
    have f : #((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) = #((Ico x (x + X)).filter ((n A : ℤ) ∣ ·)) :=
      card_nbij' (fun k ↦ x + k) (fun t ↦ (t - x).toNat)
        (fun k hk ↦ by simp only [coe_filter, mem_range, ᾠ, mem_Ico] at hk ⊢; exact ⟨⟨by omega, by omega⟩, hk.2⟩)
        (fun t ht ↦ by simp only [coe_filter, mem_range, ᾠ, mem_Ico] at ht ⊢; exact ⟨by omega, by rw [Int.toNat_of_nonneg Æ]; simpa using ht.2⟩)
        (fun _ _ ↦ by simp) fun t ht ↦ by simp at ht; simp; omega
    let H := Int.Ico_filter_dvd_card x (x + X) (r := n A) (Ð (o))
    set u : ℚ := x / (n A : ℤ); set v : ℚ := (x + X : ℤ) / (n A : ℤ)
    rw [ï (Α.2 (Int.ceil_mono (show u ≤ v by rw [show v = u + X / n A by dsimp [u, v]; push_cast; ring]; linarith [show (0 : ℚ) ≤ X / n A by positivity])))] at H
    let j : |((⌈v⌉ - ⌈u⌉ : ℤ) : ℚ) - X / n A| ≤ 1 := by
      rw [ύ]; push_cast; have : v = u + X / n A := by dsimp [u, v]; exact É
      constructor <;> linarith [Int.le_ceil v, Int.ceil_lt_add_one v, Int.le_ceil u, Int.ceil_lt_add_one u]
    have Z : |(#((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) : ℝ) - X / n A| ≤ 1 := by
      rw [f, show (#((Ico x (x + X)).filter ((n A : ℤ) ∣ ·)) : ℝ) = ((⌈v⌉ - ⌈u⌉ : ℤ) : ℝ) by exact_mod_cast H]
      let Ὴ := (Rat.cast_le (K := ℝ)).2 j; push_cast at Ὴ ⊢; exact Ὴ
    have Y : |w A * (#((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) - X / n A)| ≤ |w A| := by rw [abs_mul]; exact ὴ (ι _) Z
    rw [ᾝ]; grind [neg_abs_le (w A * (#((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) - X / n A)), mul_sub (w A) (#((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) : ℝ) (X / n A)]
  let a : ∀ (U : Finset ℕ) (w : Finset ℕ → ℝ) (g : ℕ → ℝ), (∀ p ∈ U, 1 < g p) →
      ∑ A ∈ (ļ U), w A / ∏ p ∈ A, g p = (∏ p ∈ U, (1 - (g p)⁻¹)) * ∑ B ∈ (ļ U), (∑ A ∈ (ļ B), w A) / ∏ p ∈ B, (g p - 1) := by
    let c : ∀ {p : ℕ} {V : Finset ℕ}, p ∉ V → ∀ F : Finset ℕ → ℝ, ∑ A ∈ (insert p V).powerset, F A = ∑ A ∈ V.powerset, F A + ∑ A ∈ V.powerset, F (insert p A) := fun {p V} hpV F ↦ by
      rw [powerset_insert, sum_union (disjoint_left.2 fun A hA hB ↦ let ⟨B, _, h⟩ := mem_image.1 hB; hpV (mem_powerset.1 hA (h ▸ mem_insert_self p B))),
        sum_image fun A hA B hB h ↦ by have := congrArg (·.erase p) h; rwa [erase_insert fun Y ↦ hpV (mem_powerset.1 hA Y), erase_insert fun Y ↦ hpV (mem_powerset.1 hB Y)] at this]
    intro U; induction U using Finset.induction_on with
    | empty => intros; simp
    | insert p U hp ih =>
      intro w g J; let ῝ := J p (mem_insert_self p U); let ῏ := fun q j ↦ J q (mem_insert_of_mem j)
      rw [c hp, prod_insert hp, c hp]
      let Q : ∑ A ∈ (ļ U), w (insert p A) / ∏ q ∈ insert p A, g q = (∑ A ∈ (ļ U), w (insert p A) / ∏ q ∈ A, g q) / g p := by
        rw [ᾤ]; exact ď rfl fun A hA ↦ by rw [prod_insert fun h ↦ hp (mem_powerset.1 hA h), div_div, Ϩ]
      let ῒ : ∑ B ∈ (ļ U), (∑ A ∈ (ļ (insert p B)), w A) / ∏ q ∈ insert p B, (g q - 1) =
          ((∑ B ∈ (ļ U), (∑ A ∈ (ļ B), w A) / ∏ q ∈ B, (g q - 1)) + ∑ B ∈ (ļ U), (∑ A ∈ (ļ B), w (insert p A)) / ∏ q ∈ B, (g q - 1)) / (g p - 1) := by
        rw [← ί, ᾤ]; refine ď rfl fun B hB ↦ ?_
        let Ή : p ∉ B := fun h ↦ hp (mem_powerset.1 hB h)
        rw [c Ή, prod_insert Ή, Ϩ (g p - 1), ← div_div, add_div]
      rw [Q, ῒ, ih w g ῏, ih (fun A ↦ w (insert p A)) g ῏]
      have : g p ≠ 0 :=À
      have : g p - 1 ≠ 0 :=À
      exact Å
  let o : (X : ℝ) * (∏ q ∈ S, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z) ≤ ∑ A ∈ (ļ T), w A * X / n A := by
    let J : ∀ p ∈ T, (1 : ℝ) < p := fun p hp ↦Ð ((Ü hp).one_lt)
    let ῗ : ∀ p ∈ T, (1 : ℝ) < e p := fun p hp ↦ (J p hp).trans_le (Ð (Έ p hp))
    let E : ∀ {h : ℕ → ℝ}, (∀ p ∈ T, 1 < h p) → 0 < ∏ p ∈ T, (1 - (h p)⁻¹) := fun hh ↦ prod_pos fun p hp ↦ ţ.2 (ἥ (hh p hp))
    let M : (∏ p ∈ T, (1 - (e p : ℝ)⁻¹)) * (Ğ true y z / R z) ≤ ∑ A ∈ (ļ T), w A / ∏ p ∈ A, (e p : ℝ) := by
      rw [show Ğ true y z = ∑ A ∈ (ļ T), w A / ∏ p ∈ A, (p : ℝ) by
          rw [Ğ, b]; exact ď rfl fun A _ ↦ by dsimp [w]; split_ifs <;> simp,
        a T w _ J, a T w _ ῗ, R, mul_div_cancel_left₀ _ (E J).ne']
      refine Ø (Ĭ fun B hB ↦ ?_) (E ῗ).le
      rw [mem_powerset] at hB; rcases B.eq_empty_or_nonempty with rfl | hBne
      · simp
      rw [ĸ, ĸ]
      exact mul_le_mul_of_nonpos_left (ᾋ (prod_pos fun p hp ↦ ţ.2 (J p (hB hp)))
        (prod_le_prod (fun p hp ↦ (ţ.2 (J p (hB hp))).le) fun p hp ↦ sub_le_sub_right (by exact_mod_cast Έ p (hB hp)) 1)) (by simpa [hBne.ne_empty] using C hB)
    simp_rw [mul_div_right_comm _ (X : ℝ), ← sum_mul, Ϩ _ (X : ℝ)]
    rw [Ζ, (prod_nbij e N ῌ.injOn ῌ.surjOn fun _ _ ↦ rfl).symm]; exact Ø (by simpa [n] using M) (ĺ X)
  let ῜ : ∑ A ∈ (ļ T), |w A| ≤ #(ç true y z) := by
    rw [show ∑ A ∈ (ļ T), |w A| = ∑ d ∈ ç true y z, |(μ d : ℝ)| by rw [b]; exact ď rfl fun A _ ↦ by dsimp [w]; split_ifs <;> simp,
      card_eq_sum_ones, Nat.cast_sum, Ἵ]
    exact Ĭ fun _ _ ↦Ð (abs_moebius_le_one)
  have Ὶ : ∑ A ∈ (ļ T), w A * X / n A - ∑ A ∈ (ļ T), |w A| ≤ ∑ A ∈ (ļ T), w A * #((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) := by
    rw [← ὶ]; exact Ĭ Ί
  grind
lemma ὒ {S : Finset ℕ} (d : ∀ q ∈ S, q.Prime) (a : #S = #(Ý z)) :
    R z ≤ ∏ q ∈ S, (1 - (q : ℝ)⁻¹) := by
  obtain ⟨e, b, c⟩ := Ὣ d a
  rw [← prod_nbij e (fun p hp ↦ b.mapsTo hp) b.injOn b.surjOn fun _ _ ↦ rfl, R]
  exact prod_le_prod (fun p hp ↦ Α.2 (ᾄ (by exact_mod_cast (Ü hp).one_lt.le)))
    fun p hp ↦ sub_le_sub_left (ᾋ (by exact_mod_cast (Ü hp).pos) (Ð (c p hp))) 1
end
section
open Real Set MeasureTheory intervalIntegral Filter Topology
lemma ᾌ {s : ℝ} (a : s ∈ Icc (2 : ℝ) 4) : g 2 s = 3 * log (3 / (s - 1)) + s - 4 := by
  change Ę (max 2 (min s 4)) = _; rw [Ϟ a.2, ę a.1]; rfl
lemma ź {s : ℝ} (a : 4 ≤ s) : g 2 s = 0 := by
  change Ę (max 2 (min s 4)) = 0; rw [ὰ a, ę Ç]; norm_num [Ę]
lemma ᾍ {u v : ℝ} (hu : 2 ≤ u) (h : u ≤ v) (hv : v ≤ 4) :
    (v - u) * (4 - v) / (v - 1) ≤ Ę u - Ę v ∧ (u < v → 0 < Ę u - Ę v) := by
  let b : 0 < u - 1 :=À
  let a : 0 < v - 1 :=À
  let c : Ę u - Ę v = 3 * (-log ((u - 1) / (v - 1))) - (v - u) := by
    simp [Ę]; rw [Ť À b.ne', Ť À a.ne', Ť b.ne' a.ne']; ring
  let f : 1 - (u - 1) / (v - 1) = (v - u) / (v - 1) :=À
  refine ⟨?_, fun huv' ↦ ?_⟩
  · let g : (v - u) / (v - 1) ≤ -log ((u - 1) / (v - 1)) := by
      rw [← f]; linarith [é (ϥ b a), log_inv ((u - 1) / (v - 1)), show ((u - 1) / (v - 1))⁻¹ = (v - 1) / (u - 1) from inv_div _ _]
    rw [c, show (v - u) * (4 - v) / (v - 1) = 3 * ((v - u) / (v - 1)) - (v - u) by grind]; grind
  · let e : 1 - (u - 1) / (v - 1) < -log ((u - 1) / (v - 1)) := by
      let d : (u - 1) / (v - 1) ≠ 1 :=À
      exact Ñ (log_lt_sub_one_of_pos (ϥ b a) d)
    have : v - u ≤ 3 * ((v - u) / (v - 1)) := by rw [ἒ, ÿ a]; exact Â
    rw [c]; grind
lemma ų (i : ℕ) {s : ℝ} (a : s ≤ Ą i) : g i s = g i (Ą i) := by
  match i with
  | 0 | 1 => rfl
  | 2 =>
    let b : Ą 2 = 2 := by simp [Ą]
    rw [b] at a ⊢; change Ę (max 2 (min s 4)) = Ę (max 2 (min 2 4))
    rw [Ϟ (Û a À), ï a]; grind
  | n + 3 => change ∫ t in max s (Ą (n + 3)).._, _ = ∫ t in max (Ą (n + 3)) (Ą (n + 3)).._, _; rw [ę a, max_self]
lemma Ŭ : ∀ i, Continuous (g i)
  | 0 | 1 => è
  | 2 => by
    let hco : ContinuousOn Ę (Icc 2 4) :=
      ((î.mul ((î.div (Ĕ.sub î) fun x hx ↦ by simp; grind).log
        fun x hx ↦ div_ne_zero À Í)).add Ĕ).sub î
    exact hco.comp_continuous (è.max (Ĺ.min è)) fun s ↦ ⟨ē _ _, ᾮ À (Ἁ _ _)⟩
  | n + 3 => by
    let a : Continuous (ĵ (g (n + 2))) := ((Ŭ (n + 2)).comp (ä 1)).div
      ((ä 1).max è) fun _ ↦ (Ŷ Ϥ (ð _ _)).ne'
    let b : Continuous fun u ↦ ∫ t in u..((n : ℝ) + 5), ĵ (g (n + 2)) t := by
      rw [        funext fun u ↦ integral_symm _ _]
      exact (continuous_primitive (fun _ _ ↦ a.intervalIntegrable _ _) _).neg
    exact b.comp (Ĺ.max è)
lemma Θ : ∀ (i : ℕ) {s : ℝ}, (i : ℝ) + 2 ≤ s → g i s = 0
  | 0, _, _ | 1, _, _ => rfl
  | 2, _, hs => ź (by norm_num at hs ⊢; linarith)
  | n + 3, s, hs => by
    push_cast at hs
    let hc := (by unfold Ą; split_ifs <;> norm_num : Ą (n + 3) ≤ 3).trans (Ñ (n.cast_nonneg (α := ℝ)))
    change ∫ t in max s (Ą (n + 3))..((n : ℝ) + 5), ĵ (g (n + 2)) t = 0
    rw [ï hc, ê (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    intro t a; rw [uIcc_of_ge À] at a
    simp only [ĵ]; rw [Θ (n + 2) (Õ (a.1)), ᾬ]
lemma Ι : ∀ (i : ℕ) (s : ℝ), 0 ≤ g i s
  | 0, _ | 1, _ => ø
  | 2, s => by
    have := (ᾍ (ē 2 (min s 4)) (ᾮ À (Ἁ s 4)) ø).1
    rw [show Ę 4 = 0 by norm_num [Ę]] at this; simpa [g] using this
  | n + 3, s => by
    rcases Ἑ ((n : ℝ) + 5) s with a | a
    · rw [Θ (n + 3) À]
    · exact integral_nonneg (ᾮ a.le (Ò (show Ą (n + 3) ≤ 3 by unfold Ą; split_ifs <;> norm_num) (n.cast_nonneg (α := ℝ))))
        fun _ _ ↦ Ē (Ι (n + 2) _) (ό ᾇ (ð _ _))
lemma Ἧ : ∀ i, Antitone (g i)
  | 0 | 1 => antitone_const
  | 2 => fun u v huv ↦ by
    let h := (ᾍ (ē 2 (min u 4)) (Ὢ ø (min_le_min huv ø)) (ᾮ À (Ἁ v 4))).1
    let d : 0 ≤ max 2 (min v 4) - max 2 (min u 4) := Α.2 (Ὢ ø (min_le_min huv ø))
    let b : 0 ≤ 4 - max 2 (min v 4) := Α.2 (ᾮ À (Ἁ v 4))
    let c : 0 ≤ max 2 (min v 4) - 1 :=À
    change Ę _ ≤ Ę _; exact Ñ (Ē (þ d b) c)
  | n + 3 => fun u v huv ↦ by
    let a : Continuous (ĵ (g (n + 2))) := ((Ŭ (n + 2)).comp (ä 1)).div
      ((ä 1).max è) fun _ ↦ (Ŷ Ϥ (ð _ _)).ne'
    change ∫ t in max v (Ą (n + 3)).._, _ ≤ ∫ t in max u (Ą (n + 3)).._, _
    rw [← ř (a.intervalIntegrable (max u (Ą (n + 3))) (max v (Ą (n + 3)))) (a.intervalIntegrable _ _)]
    have : 0 ≤ ∫ t in max u (Ą (n + 3))..max v (Ą (n + 3)), ĵ (g (n + 2)) t :=
      integral_nonneg (Ὢ huv ø) fun _ _ ↦ Ē (Ι (n + 2) _) (ό ᾇ (ð _ _))
    grind
lemma ō {h : ℝ → ℝ} {s b : ℝ} (a : s ≤ b)
    (c : IntegrableOn h (Ioc s b)) (e : ∀ t, b ≤ t → h t = 0) :
    IntegrableOn h (Ioi s) ∧ ∫ t in Ioi s, h t = ∫ t in s..b, h t := by
  let d : IntegrableOn h (Ioi s) := by
    rw [← Ioc_union_Ioi_eq_Ioi a]
    exact c.union (integrableOn_zero.congr_fun (fun t ht ↦ (e t (ᾯ ht)).symm) ŕ)
  refine ⟨d, ?_⟩
  have := integral_Ioi_sub_Ioi d a
  rwa [setIntegral_eq_zero_of_forall_eq_zero (t := Ioi b) (fun t ht ↦ e t (ᾯ ht)), ὓ] at this
lemma Ἓ (n : ℕ) {s : ℝ} (f : Ą (n + 3) ≤ s) :
    IntegrableOn (fun t ↦ g (n + 2) (t - 1) / (t - 1)) (Ioi s) ∧ g (n + 3) s = ∫ t in Ioi s, g (n + 2) (t - 1) / (t - 1) := by
  let h2 : 2 ≤ Ą (n + 3) := by unfold Ą; split_ifs <;> grind
  let e : ∀ t, (n : ℝ) + 5 ≤ t → g (n + 2) (t - 1) / (t - 1) = 0 := fun t ht ↦ by
    rw [Θ (n + 2) À, ᾬ]
  rcases Ἑ s ((n : ℝ) + 5) with a | a
  · let c : ContinuousOn (fun t ↦ g (n + 2) (t - 1) / (t - 1)) (Icc s ((n : ℝ) + 5)) :=
      (ć ((Ŭ (n + 2)).comp (ä 1))).div (ć (ä 1)) fun t ht ↦À
    obtain ⟨d, b⟩ := ō a (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) e
    refine ⟨d, ?_⟩; rw [b]; change ∫ t in max s (Ą (n + 3)).._, _ = _; rw [ï f]
    exact ê fun t ht ↦ by rw [Ā a] at ht; rw [ĵ, ï À]
  · obtain ⟨d, b⟩ := ō ø È fun t ht ↦ e t Á
    exact ⟨d, by rw [b, integral_same, Θ (n + 3) À]⟩
lemma ľ : 1 < log 3 :=Ñ (log_three_gt_d9)
lemma ἰ (n : ℕ) {s : ℝ} (c : s ∈ Icc (2 : ℝ) 4) :
    g (2 * n + 4) s = g (2 * n + 4) 4 + g (2 * n + 3) 3 * log (3 / (s - 1)) := by
  let f : Ą (2 * n + 1 + 3) = 2 := by simp [Ą, show Even (2 * n + 1 + 3) from ⟨n + 2, by ring⟩]
  let b : Ą (2 * n + 3) = 3 := by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]
  let d : Continuous (ĵ (g (2 * n + 1 + 2))) := ((Ŭ _).comp (ä 1)).div
    ((ä 1).max è) fun _ ↦ (Ŷ Ϥ (ð _ _)).ne'
  let a : g (2 * n + 4) s - g (2 * n + 4) 4 = ∫ t in s..4, ĵ (g (2 * n + 1 + 2)) t := by
    rw [show 2 * n + 4 = 2 * n + 1 + 3 by ring]
    change (∫ t in max s (Ą (2 * n + 1 + 3)).._, _) - (∫ t in max 4 (Ą (2 * n + 1 + 3)).._, _) = _
    rw [f, ï c.1, ï À,
      ← ř (d.intervalIntegrable s 4) (d.intervalIntegrable 4 _)]; ring
  let e : ∫ t in s..4, ĵ (g (2 * n + 1 + 2)) t = ∫ t in s..4, g (2 * n + 3) 3 * (1 / (t - 1)) :=
    ê fun t ht ↦ by
      rw [Ā c.2] at ht
      rw [ĵ, ï À, show 2 * n + 1 + 2 = 2 * n + 3 by ring,
        ų _ (by rw [b]; grind), b, mul_one_div]
  rw [e, ĉ, integral_comp_sub_right (fun x ↦ 1 / x),
    integral_one_div_of_pos À À] at a
  norm_num at a; exact Á
def Ő : ℝ := 81
def Ŀ : ℝ := (1 + 3 * log 3) / 6
lemma ἢ : 0 ≤ Ő ∧ 0 < Ŀ ∧ Ŀ < 1 ∧
    (∀ n s, 2 ≤ s → g (2 * n + 2) s ≤ Ő * Ŀ ^ n * s * exp (-s)) ∧
    (∀ n s, 1 ≤ s → g (2 * n + 3) s ≤ Ő * (exp 1 / 3) * Ŀ ^ n * s * exp (-s)) := by
  let r : 0 ≤ Ő := by norm_num [Ő]
  let w : 0 < Ŀ := by rw [Ŀ]; exact Ñ (ľ)
  let L : Ŀ < 1 := by rw [Ŀ]; exact Ñ (log_three_lt_d9)
  let b : ∀ {n : ℕ} {C s : ℝ}, 0 ≤ C → Ą (n + 3) ≤ s → (∀ u, s - 1 ≤ u → g (n + 2) u ≤ C * u * exp (-u)) → g (n + 3) s ≤ C * exp (1 - s) := fun {n C s} A c hb ↦ by
    rcases Ἑ s ((n : ℝ) + 5) with o | o
    · let h2 : 2 ≤ s := Û (by unfold Ą; split_ifs <;> grind : 2 ≤ Ą (n + 3)) c
      let G : g (n + 3) s = ∫ t in s..((n : ℝ) + 5), g (n + 2) (t - 1) / (t - 1) := by
        change ∫ t in max s (Ą (n + 3)).._, _ = _; rw [ï c]
        exact ê fun t ht ↦ by rw [Ā o] at ht; rw [ĵ, ï À]
      let v : IntervalIntegrable (fun t ↦ g (n + 2) (t - 1) / (t - 1)) volume s ((n : ℝ) + 5) :=
        (æ ((ć ((Ŭ _).comp (ä 1))).div (ć (ä 1)) fun t ht ↦ by rw [Ā o] at ht; grind))
      let l : Continuous fun t ↦ C * exp (1 - t) := è.mul (continuous_exp.comp (è.sub Ĺ))
      rw [G]
      refine (ă o v (l.intervalIntegrable _ _) fun t ht ↦ by
        rw [ü À]; have := hb (t - 1) À; rw [show exp (-(t - 1)) = exp (1 - t) by ring_nf] at this; grind).trans ?_
      rw [Ć (f := fun t ↦ -(C * exp (1 - t))) (fun t _ ↦ ((((ą t).const_sub 1).exp.const_mul C).neg).congr_deriv Ä) (l.intervalIntegrable _ _)]
      exact Ñ (þ A (Ď (1 - ((n : ℝ) + 5))).le)
    · rw [Θ (n + 3) Ï]; exact Ã
  let q : ∀ n, (∀ s, 2 ≤ s → g (2 * n + 2) s ≤ Ő * Ŀ ^ n * s * exp (-s)) →
      ∀ s, 1 ≤ s → g (2 * n + 3) s ≤ Ő * (exp 1 / 3) * Ŀ ^ n * s * exp (-s) := fun n H s c ↦ by
    let A : 0 ≤ Ő * Ŀ ^ n := þ r (pow_nonneg w.le _)
    let j : Ą (2 * n + 3) = 3 := by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]
    let M : ∀ t, 3 ≤ t → g (2 * n + 3) t ≤ Ő * Ŀ ^ n * exp (1 - t) := fun t ht ↦ b A (by rw [j]; exact ht) fun u hu ↦ H u À
    let D : ∀ t, 3 ≤ t → Ő * Ŀ ^ n * exp (1 - t) ≤ Ő * (exp 1 / 3) * Ŀ ^ n * t * exp (-t) := fun t ht ↦ by
      rw [show exp (1 - t) = exp 1 * exp (-t) by rw [← Ħ, ← ὇]]
      exact Ó (þ (þ (þ A (Ď (-t)).le) (Ď 1).le) (Α.2 ht))
    rcases ě 3 s with m | m
    · exact Û (M s m) (D s m)
    · rw [show g (2 * n + 3) s = g (2 * n + 3) 3 by have := ų (2 * n + 3) (s := s) (by rw [j]; exact m); rwa [j] at this]
      let R : 3 * exp (-3) ≤ s * exp (-s) := by
        have : 3 ≤ s * exp (3 - s) :=Ó (œ (3 - s))
        rw [show exp (-s) = exp (3 - s) * exp (-3) by rw [← Ħ]; congr 1; ring]; exact Ó (Ď (-3 : ℝ))
      exact Û (M 3 ø) <| Û (D 3 ø) (Ñ (Ø R (Ã: 0 ≤ Ő * (exp 1 / 3) * Ŀ ^ n)))
  let k : ∀ {s : ℝ}, s ∈ Icc (2 : ℝ) 4 → s⁻¹ * exp (s - 3) * (1 + 3 * log (3 / (s - 1))) ≤ (1 + 3 * log 3) / (2 * exp 1) := by
    set ψ : ℝ → ℝ := fun s ↦ s⁻¹ * exp (s - 3) * (1 + 3 * log (3 / (s - 1)))
    let hψd : ∀ {x : ℝ}, 1 < x → HasDerivAt ψ (exp (x - 3) * ((x - 1) * (1 + 3 * log (3 / (x - 1))) - 3 * x / (x - 1)) / x ^ 2) x := fun {x} hx ↦
      ((((ą x).inv À).mul ((ą x).sub_const 3).exp).mul
        ((((hasDerivAt_const x (3 : ℝ)).div ((ą x).sub_const 1) À).log (div_ne_zero À À)).const_mul 3 |>.const_add 1)).congr_deriv Í
    let z : AntitoneOn ψ (Icc 2 4) := ᾜ (convex_Icc 2 4)
      (fun x hx ↦ (hψd À).continuousAt.continuousWithinAt) (fun x hx ↦ (hψd (by rw [Ὰ] at hx; grind)).hasDerivWithinAt) fun x hx ↦ by
        rw [Ὰ] at hx; set y := x - 1; let p : 0 < y :=À
        let S : 1 + 3 * log (3 / y) ≤ -3 / 4 + 6 / y := by
          let T := é (Ã:0 < 2 / y); rw [Ť À p.ne'] at T; rw [Ť À p.ne']
          linarith [log_three_lt_d9, ϳ, show 6 / y = 3 * (2 / y) by ring]
        let Q : y * (1 + 3 * log (3 / y)) ≤ 3 * (y + 1) / y := by
          let F := Ø S p.le; rw [mul_add y (-3 / 4), show y * (6 / y) = 6 by field_simp] at F
          rw [ÿ p]; exact Ó (ἕ (y - 2))
        exact div_nonpos_of_nonpos_of_nonneg (χ (Ď _).le (sub_nonpos.2 À)) Ã
    intro s c
    exact å (z ⟨ø, by grind⟩ c c.1) (by dsimp [ψ]; rw [show exp ((2 : ℝ) - 3) = (exp 1)⁻¹ by rw [← exp_neg]; norm_num]; norm_num; field_simp)
  let e : ∀ n s, 2 ≤ s → g (2 * n + 2) s ≤ Ő * Ŀ ^ n * s * exp (-s) := by
    intro n; induction n with
    | zero =>
      intro s c; simp [Ő]
      rcases ě s 4 with a | a
      · let P : g 2 s ≤ 2 := Û (Ἧ 2 c) (by rw [ᾌ ⟨ø, by norm_num⟩]; norm_num [Ę]; linarith [log_three_lt_d9])
        let J : exp 4 ≤ 81 := by
          have := Ľ (Ď 1).le (Ñ (Η): exp 1 ≤ 3) 4
          rw [← exp_nat_mul] at this; norm_num at this; exact this
        let F : 1 ≤ 81 * exp (-s) := by
          rw [exp_neg, ← ĸ, one_le_div (Ď s)]; exact Û (ģ.2 a) J
        exact Ó (Ď (-s))
      · rw [ź a]; exact Ã
    | succ n ih =>
      intro s c; rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]
      let H := q n ih; let A : 0 ≤ Ő * (exp 1 / 3) * Ŀ ^ n :=Ã
      let N : ∀ t, 2 ≤ t → g (2 * n + 4) t ≤ Ő * (exp 1 / 3) * Ŀ ^ n * exp (1 - t) := fun t ht ↦ by
        rw [show 2 * n + 4 = 2 * n + 1 + 3 by ring]
        exact b A (by simp [Ą, show Even (2 * n + 1 + 3) from ⟨n + 2, by ring⟩]; exact ht) fun u hu ↦ by rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring]; exact H u À
      rcases ě 4 s with a | a
      · refine Û (N s c) ?_; rw [show exp (1 - s) = exp 1 * exp (-s) by rw [← Ħ]; ring_nf, pow_succ]
        let F : exp 1 ^ 2 / 3 ≤ Ŀ * s := by rw [Ŀ]; nlinarith [Η, Ď 1, ľ]
        exact Ó (Ø F (þ (þ r (pow_nonneg w.le n)) (Ď (-s)).le))
      · rw [ἰ n ⟨c, a⟩]
        let K := N 4 À; rw [show (1 : ℝ) - 4 = -3 by grind] at K
        let B : 0 ≤ log (3 / (s - 1)) := Ė ((ÿ À).2 À)
        let E : g (2 * n + 4) 4 + g (2 * n + 3) 3 * log (3 / (s - 1)) ≤ Ő * (exp 1 / 3) * Ŀ ^ n * ((s⁻¹ * exp (s - 3) * (1 + 3 * log (3 / (s - 1)))) * s * exp (-s)) := by
          rw [show (s⁻¹ * exp (s - 3) * (1 + 3 * log (3 / (s - 1)))) * s * exp (-s) = exp (-3) * (1 + 3 * log (3 / (s - 1))) by
            rw [← show exp (s - 3) * exp (-s) = exp (-3) by rw [← Ħ]; ring_nf]; field_simp]
          exact Ó (Ú (H 3 Ç) B)
        exact å (Û E <| le_of_eq_of_le Ä <| Ø (Ú (k ⟨c, a⟩) (Ã: 0 ≤ s * exp (-s))) A) (by rw [pow_succ, Ŀ]; field_simp; ring)
  exact ⟨r, w, L, e, fun n ↦ q n (e n)⟩
lemma ἱ (i : ℕ) (s : ℝ) : g i s ≤ g i (Ą i) := by
  rcases ě (Ą i) s with h | h
  · exact Ἧ i h
  · rw [ų i h]
lemma ł (s : ℝ) : Summable fun n ↦ g (2 * n + 2) s := by
  obtain ⟨_, b, a, c, _⟩ := ἢ
  exact Summable.of_nonneg_of_le (fun _ ↦ Ι _ _) (fun n ↦ Û (ἱ (2 * n + 2) s) <| by
    rw [show Ą (2 * n + 2) = 2 by simp [Ą, show Even (2 * n + 2) from ⟨n + 1, by ring⟩]]; exact å (c n 2 ø) Ä) ((ŏ b.le a).mul_left (Ő * 2 * exp (-2)))
lemma ν (s : ℝ) : Summable fun n ↦ g (2 * n + 3) s := by
  obtain ⟨_, b, a, _, c⟩ := ἢ
  exact Summable.of_nonneg_of_le (fun _ ↦ Ι _ _) (fun n ↦ Û (ἱ (2 * n + 3) s) <| by
    rw [show Ą (2 * n + 3) = 3 by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]]; exact å (c n 3 Ç) Ä) ((ŏ b.le a).mul_left (Ő * (exp 1 / 3) * 3 * exp (-3)))
lemma ϫ : Continuous Ĥ := by
  obtain ⟨_, b, a, c, _⟩ := ἢ
  exact continuous_tsum (fun _ ↦ Ŭ _) ((ŏ b.le a).mul_left (Ő * 2 * exp (-2))) fun n s ↦ by
    rw [š (Ι _ _)]; exact Û (ἱ (2 * n + 2) s) <| by
      rw [show Ą (2 * n + 2) = 2 by simp [Ą, show Even (2 * n + 2) from ⟨n + 1, by ring⟩]]; exact å (c n 2 ø) Ä
lemma Ϭ : Continuous Ķ := by
  obtain ⟨_, b, a, _, c⟩ := ἢ
  exact continuous_tsum (fun _ ↦ Ŭ _) ((ŏ b.le a).mul_left (Ő * (exp 1 / 3) * 3 * exp (-3))) fun n s ↦ by
    rw [š (Ι _ _)]; exact Û (ἱ (2 * n + 3) s) <| by
      rw [show Ą (2 * n + 3) = 3 by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]]; exact å (c n 3 Ç) Ä
lemma ϵ (s : ℝ) : 0 ≤ Ĥ s := tsum_nonneg fun _ ↦ Ι _ _
lemma Κ (s : ℝ) : 0 ≤ Ķ s := tsum_nonneg fun _ ↦ Ι _ _
lemma Ὑ (s : ℝ) : 0 < Ĥ s := by
  let a : ∀ (i : ℕ), 2 ≤ i → ∀ {s : ℝ}, s < i + 2 → 0 < g i s := by
    intro i; induction i with
    | zero => intro h; omega
    | succ k ih =>
      rcases k with _ | _ | n
      · intro h; omega
      · intro _ s b; norm_num at b
        let h := (ᾍ (ē 2 (min s 4)) (ᾮ À (Ἁ s 4)) ø).2 (max_lt À ((min_le_left s 4).trans_lt b))
        rwa [show Ę 4 = 0 by norm_num [Ę], ὓ] at h
      · intro _ s b; push_cast at b
        let c : Continuous (ĵ (g (n + 2))) := ((Ŭ _).comp (ä 1)).div ((ä 1).max è) fun _ ↦ (Ŷ Ϥ (ð _ _)).ne'
        refine intervalIntegral_pos_of_pos_on (c.intervalIntegrable _ _) (fun t ht ↦ ?_) (max_lt Á (Ò (show Ą (n + 3) ≤ 3 by unfold Ą; split_ifs <;> norm_num) (n.cast_nonneg (α := ℝ))))
        let h3 : 2 ≤ t := by linarith [ht.1, ð s (Ą (n + 3)), show 2 ≤ Ą (n + 3) by unfold Ą; split_ifs <;> norm_num]
        rw [ĵ, ï À]; exact ϥ (ih Æ À) À
  set n := ⌈s⌉₊
  exact (a (2 * n + 2) Æ (by push_cast; linarith [ϟ s, (ĺ n : (0 : ℝ) ≤ n)])).trans_le ((ł s).le_tsum n fun _ _ ↦ Ι _ _)
lemma ἃ : Antitone Ĥ := fun _ _ h ↦ Summable.tsum_le_tsum (fun _ ↦ Ἧ _ h) (ł _) (ł _)
lemma Ἷ : Antitone Ķ := fun _ _ h ↦ Summable.tsum_le_tsum (fun _ ↦ Ἧ _ h) (ν _) (ν _)
lemma ὺ {s : ℝ} (b : s ≤ 2) : Ĥ s = Ĥ 2 := ᾡ fun n ↦ by
  let a : Ą (2 * n + 2) = 2 := by simp [Ą, show Even (2 * n + 2) from ⟨n + 1, by ring⟩]
  rw [ų _ (a ▸ b), a]
lemma Ἔ {s : ℝ} (b : s ≤ 3) : Ķ s = Ķ 3 := ᾡ fun n ↦ by
  let a : Ą (2 * n + 3) = 3 := by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]
  rw [ų _ (a ▸ b), a]
lemma Ὁ : (∀ t, 2 ≤ t → Ĥ t ≤ Ő * (1 - Ŀ)⁻¹ * t * exp (-t)) ∧
    (∀ t, 1 ≤ t → Ķ t ≤ Ő * (exp 1 / 3) * (1 - Ŀ)⁻¹ * t * exp (-t)) := by
  obtain ⟨_, a, b, c, d⟩ := ἢ
  exact ⟨fun t ht ↦ å (Summable.tsum_le_tsum (fun n ↦ å (c n t ht) Ä) (ł _) ((ŏ a.le b).mul_left (Ő * t * exp (-t)))) (by rw [tsum_mul_left, tsum_geometric_of_lt_one a.le b]; ring),
    fun t ht ↦ å (Summable.tsum_le_tsum (fun n ↦ å (d n t ht) Ä) (ν _) ((ŏ a.le b).mul_left (Ő * (exp 1 / 3) * t * exp (-t)))) (by rw [tsum_mul_left, tsum_geometric_of_lt_one a.le b]; ring)⟩
lemma Ŵ {s : ℝ} (hs : 2 ≤ s) : IntegrableOn (fun t ↦ Ķ (t - 1) / (t - 1)) (Ioi s) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi s Ϥ).const_mul (Ő * (exp 1 / 3) * (1 - Ŀ)⁻¹ * exp 1))
    (((ć (Ϭ.comp (ä 1))).div (ć (ä 1)) fun t ht ↦ by linarith [ht.out]).aestronglyMeasurable ŕ) ?_
  filter_upwards [ae_restrict_mem ŕ] with t ht
  rw [š (Ē (Κ _) (Ñ (ht.out))), ü (Ñ (ht.out))]
  have a := Ὁ.2 (t - 1) (Ñ (ht.out))
  rw [show exp (-(t - 1)) = exp 1 * exp (-t) by rw [← Ħ]; congr 1; ring] at a; simp only [neg_one_mul]; exact Á
lemma ϑ {s : ℝ} (hs : 3 ≤ s) : IntegrableOn (fun t ↦ Ĥ (t - 1) / (t - 1)) (Ioi s) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi s Ϥ).const_mul (Ő * (1 - Ŀ)⁻¹ * exp 1))
    (((ć (ϫ.comp (ä 1))).div (ć (ä 1)) fun t ht ↦ by linarith [ht.out]).aestronglyMeasurable ŕ) ?_
  filter_upwards [ae_restrict_mem ŕ] with t ht
  rw [š (Ē (ϵ _) (Ñ (ht.out))), ü (Ñ (ht.out))]
  have a := Ὁ.1 (t - 1) (Ñ (ht.out))
  rw [show exp (-(t - 1)) = exp 1 * exp (-t) by rw [← Ħ]; congr 1; ring] at a; simp only [neg_one_mul]; exact Á
lemma Ἕ {s : ℝ} (d : 2 ≤ s) : Ĥ s = (∫ t in Ioi s, Ķ (t - 1) / (t - 1)) + g 2 s := by
  let b : ∀ n : ℕ, IntegrableOn (fun t ↦ g (2 * n + 3) (t - 1) / (t - 1)) (Ioi s) ∧
      g (2 * (n + 1) + 2) s = ∫ t in Ioi s, g (2 * n + 3) (t - 1) / (t - 1) := fun n ↦ by
    have := Ἓ (2 * n + 1) (s := s) (by simp [Ą, show Even (2 * n + 1 + 3) from ⟨n + 2, by ring⟩]; exact d)
    rwa [show 2 * n + 1 + 3 = 2 * (n + 1) + 2 by ring, show 2 * n + 1 + 2 = 2 * n + 3 by ring] at this
  let a :=
    ((summable_nat_add_iff (f := fun n ↦ g (2 * n + 2) s) 1).mpr (ł s)).congr fun n ↦ (b n).2
  let e : ∑' n, ∫ t in Ioi s, g (2 * n + 3) (t - 1) / (t - 1) = ∫ t in Ioi s, Ķ (t - 1) / (t - 1) := by
    rw [ᾙ (fun n ↦ (b n).1) (a.congr fun n ↦ ᾃ ŕ fun t ht ↦
      (š (Ē (Ι _ _) À)).symm)]
    congr 1; funext t; exact tsum_div_const
  let c := (ł s).tsum_eq_zero_add
  rw [ᾡ fun n ↦ (b n).2, e] at c; rw [Ĥ, c, add_comm]
lemma ἞ {s : ℝ} (b : 3 ≤ s) : Ķ s = ∫ t in Ioi s, Ĥ (t - 1) / (t - 1) := by
  let a : ∀ n : ℕ, IntegrableOn (fun t ↦ g (2 * n + 2) (t - 1) / (t - 1)) (Ioi s) ∧
      g (2 * n + 3) s = ∫ t in Ioi s, g (2 * n + 2) (t - 1) / (t - 1) := fun n ↦
    Ἓ (2 * n) (by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]; exact b)
  rw [Ķ, ᾡ fun n ↦ (a n).2, ᾙ (fun n ↦ (a n).1)
    (((ν s).congr fun n ↦ (a n).2).congr fun n ↦ ᾃ ŕ fun t ht ↦
      (š (Ē (Ι _ _) À)).symm)]
  congr 1; funext t; exact tsum_div_const
lemma Ψ {s : ℝ} (b : s ∈ Icc (2 : ℝ) 4) : Ĥ s = Ĥ 4 + (Ķ 3 + 3) * log (3 / (s - 1)) + s - 4 := by
  let a := (ł s).tsum_eq_zero_add; let c := (ł 4).tsum_eq_zero_add
  let e : ∀ n : ℕ, g (2 * (n + 1) + 2) s = g (2 * (n + 1) + 2) 4 + g (2 * n + 3) 3 * log (3 / (s - 1)) := fun n ↦ by
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]; exact ἰ n b
  rw [ᾡ e, Summable.tsum_add ((summable_nat_add_iff (f := fun n ↦ g (2 * n + 2) 4) 1).mpr (ł 4))
    ((ν 3).mul_right _), tsum_mul_right] at a
  rw [Ĥ, Ĥ, a, c, Ķ]; simp; rw [ᾌ b, ź ø]; ring
def ĥ (s : ℝ) : ℝ := Ĥ s + Ķ s + max (3 - s) 0
lemma Β {s : ℝ} (a : s ≤ 3) : ĥ s = 3 + Ķ 3 - s + Ĥ s := by
  rw [ĥ, ï À, Ἔ a]; ring
lemma ŀ : Continuous ĥ :=
  (ϫ.add Ϭ).add ((è.sub Ĺ).max è)
lemma ἄ : Antitone ĥ := fun u v h ↦ by
  rw [ĥ, ĥ]; linarith [ἃ h, Ἷ h, Ὢ (Á:3 - v ≤ 3 - u) (le_refl (0 : ℝ))]
def ŧ (s : ℝ) : ℝ := (s - 1) * ĥ s - ∫ x in (s - 1)..s, ĥ x
lemma ὚ {b : ℝ} (w : 3 ≤ b) : ŧ b = ŧ 3 := by
  let f : ∀ s, ŧ s = (s - 1) * ĥ s - ((∫ x in (0 : ℝ)..s, ĥ x) - ∫ x in (0 : ℝ)..(s - 1), ĥ x) := fun s ↦ by
    rw [ŧ, integral_interval_sub_left (ŀ.intervalIntegrable _ _) (ŀ.intervalIntegrable _ _)]
  let d : Continuous ŧ := by
    let o : Continuous fun u ↦ ∫ x in (0 : ℝ)..u, ĥ x := continuous_primitive (fun _ _ ↦ ŀ.intervalIntegrable _ _) 0
    rw [funext f]; exact ((Ĺ.sub è).mul ŀ).sub (o.sub (o.comp (Ĺ.sub è)))
  let g : ∀ {k : ℝ → ℝ} {a s : ℝ}, IntegrableOn k (Ioi a) → ContinuousOn k (Ioi a) → a < s → HasDerivAt (fun u ↦ ∫ t in Ioi u, k t) (-k s) s :=
    fun {k a s} hint hc has ↦
      ((integral_hasDerivAt_right ((intervalIntegrable_iff_integrableOn_Ioc_of_le has.le).2 (hint.mono_set Ioc_subset_Ioi_self))
        (hc.stronglyMeasurableAtFilter isOpen_Ioi s has) (hc.continuousAt (Ἂ has))).const_sub (∫ t in Ioi a, k t)).congr_of_eventuallyEq <| by
          filter_upwards [Ἂ has] with u hu; exact Ñ (integral_Ioi_sub_Ioi hint (ᾯ hu))
  let j : ∀ {s : ℝ}, 3 < s → s ≠ 4 → HasDerivAt ŧ 0 s := fun {s} hs3 hs4 ↦ by
    let r : s - 1 ≠ 0 :=À
    let q : HasDerivAt Ķ (-(Ĥ (s - 1) / (s - 1))) s :=
      (g (ϑ ø) (((ć (ϫ.comp (ä 1))).div (ć (ä 1))
        fun t (ht : 1 < t) ↦ by grind).mono (Ioi_subset_Ioi (À: (1 : ℝ) ≤ 3))) hs3).congr_of_eventuallyEq <| by
          filter_upwards [Ἂ hs3] with u hu; exact ἞ (ᾯ hu)
    let p : ∀ {u : ℝ}, 3 ≤ u → ĥ u = Ĥ u + Ķ u := fun hu ↦ by rw [ĥ, ę À, ᾱ]
    let e : ĥ =ᶠ[𝓝 s] fun u ↦ Ĥ u + Ķ u := by filter_upwards [Ἂ hs3] with u hu; exact p (ᾯ hu)
    let v : HasDerivAt ĥ (-(ĥ (s - 1) / (s - 1))) s := by
      rcases lt_or_gt_of_ne hs4 with n | n
      · let m : HasDerivAt Ĥ (1 - (Ķ 3 + 3) / (s - 1)) s :=
          (((((((ą s).sub_const 1).log r).const_sub (log 3)).const_mul (Ķ 3 + 3)).const_add (Ĥ 4)).add
            (ą s) |>.sub_const 4 |>.congr_deriv À).congr_of_eventuallyEq <| by
              filter_upwards [Ioo_mem_nhds (À: (2 : ℝ) < s) n] with u hu
              simp; rw [Ψ ⟨hu.1.le, hu.2.le⟩, Ť À À]
        refine Ă (ī (m.add q) e) ?_; rw [Β À]; grind
      · let m : HasDerivAt Ĥ (-(Ķ (s - 1) / (s - 1))) s :=
          (g (Ŵ ø) (((ć (Ϭ.comp (ä 1))).div (ć (ä 1))
            fun t (ht : 1 < t) ↦ by grind).mono (Ioi_subset_Ioi (À: (1 : ℝ) ≤ 2))) À).congr_of_eventuallyEq <| by
              filter_upwards [Ἂ n] with u hu; rw [Ἕ À, ź hu.out.le, ᾱ]
        refine Ă (ī (m.add q) e) ?_; rw [p À]; grind
    let o : ∀ u, HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, ĥ x) (ĥ u) u := fun u ↦ (ŀ.integral_hasStrictDerivAt 0 u).hasDerivAt
    rw [funext f]; refine ((((ą s).sub_const 1).mul v).sub ((o s).sub (HasDerivAt.comp_sub_const s 1 (o (s - 1))))).congr_deriv ?_
    have : s - 1 ≠ 0 :=À
    grind
  let l : ∀ {a c : ℝ}, a ≤ c → (∀ x ∈ Ioo a c, HasDerivAt ŧ 0 x) → ŧ c = ŧ a := fun {a c} hac hd ↦ by
    rcases eq_or_lt_of_le hac with rfl | h
    · rfl
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope ŧ (fun _ ↦ (0 : ℝ)) h (ć d) hd
      rw [eq_div_iff (À: c - a ≠ 0), zero_mul] at hξ; grind
  rcases ě b 4 with n | n
  · exact l w fun x hx ↦ j hx.1 À
  · rw [l n fun x hx ↦ j À À, l À fun x hx ↦ j hx.1 À]
lemma Ὓ : ŧ 3 = 0 := by
  obtain ⟨h, j, k, he, ho⟩ := ἢ
  set C := Ő * (1 - Ŀ)⁻¹ + Ő * (exp 1 / 3) * (1 - Ŀ)⁻¹
  let d : Tendsto ŧ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (ᾘ 2).const_mul (C * exp 1))
    filter_upwards [í (4 : ℝ)] with b hb
    rw [norm_eq_abs]
    let a : ∀ x, 0 ≤ ĥ x := fun x ↦ by rw [ĥ]; linarith [ϵ x, Κ x, ð (3 - x) 0]
    let e : ĥ (b - 1) ≤ C * (b - 1) * exp (-(b - 1)) := by
      rw [ĥ, ę Á, ᾱ]
      let hf := Ὁ.1 (b - 1) Á; let hF := Ὁ.2 (b - 1) Á
      dsimp [C]; exact Á
    let l : 0 ≤ ∫ x in (b - 1)..b, ĥ x := integral_nonneg Á fun x _ ↦ a x
    let g : ∫ x in (b - 1)..b, ĥ x ≤ ĥ (b - 1) := by
      simpa using ă (μ := volume) (Á: b - 1 ≤ b) (ŀ.intervalIntegrable _ _) (Ϻ (c := ĥ (b - 1))) fun x hx ↦ ἄ hx.1
    let hQ : |ŧ b| ≤ b * ĥ (b - 1) := by rw [ŧ, ύ]; constructor <;> nlinarith [ἄ (Á:b - 1 ≤ b), a b]
    rw [show exp (-(b - 1)) = exp 1 * exp (-b) by rw [← Ħ]; ring_nf] at e
    let f : 0 ≤ C := by have : 0 ≤ (1 - Ŀ)⁻¹ := inv_nonneg.2 Á; exact Ã
    nlinarith [Ø e (Á: (0 : ℝ) ≤ b), þ (þ (þ f (Ď 1).le) (Ď (-b)).le) (Á: (0 : ℝ) ≤ b)]
  exact tendsto_nhds_unique (ἁ.congr' (by filter_upwards [í (3 : ℝ)] with b hb; exact (὚ hb).symm)) d
lemma ὀ : Ĥ 4 + (Ķ 3 + 3) * log 3 = 4 := by
  set K := Ķ 3 + 3; set c := Ķ 3 - 1 + Ĥ 4
  let d : ∫ x in (2 : ℝ)..3, ĥ x = c + K * (2 * (log 3 - log 2) - log 3 + 1) := by
    let a : ∫ x in (2 : ℝ)..3, ĥ x = ∫ x in (2 : ℝ)..3, (c + K * (log 3 - log (x - 1))) :=
      ê fun x b ↦ by
        rw [Ā À] at b
        rw [Β b.2, Ψ ⟨b.1, by grind⟩, Ť À À]; ring
    rw [a, Ć (f := fun x ↦ c * x + K * ((x - 1) * (log 3 - log (x - 1)) + x))]
    · norm_num; ring
    · intro x b; rw [Ā À] at b
      let e : x - 1 ≠ 0 :=À
      exact (((ą x).const_mul c).add (((((ą x).sub_const 1).mul
        ((((ą x).sub_const 1).log e).const_sub (log 3))).add (ą x)).const_mul K)).congr_deriv À
    · exact (î.add (î.mul (î.sub
        ((ć (ä 1)).log fun x b ↦ by rw [Ā À] at b; grind)))).intervalIntegrable
  let h := Ὓ
  rw [ŧ, show (3 : ℝ) - 1 = 2 by grind, d, show ĥ 3 = Ĥ 3 + Ķ 3 by rw [ĥ]; grind,
    Ψ ⟨by grind, by grind⟩, show (3 : ℝ) / (3 - 1) = 3 / 2 by grind, Ť À À] at h
  dsimp [K, c] at h; grind
lemma ϶ {s : ℝ} (a : s ∈ Icc (2 : ℝ) 4) : Ĥ s = s - (Ķ 3 + 3) * log (s - 1) := by
  rw [Ψ a, Ť Ç (Ñ (a.1))]; exact Ñ (ὀ)
lemma ῰a : Ĥ 2 = 2 := by rw [϶ ⟨ø, by norm_num⟩]; exact Ç
lemma Ὂ : ∀ s ∈ Icc (2 : ℝ) 4, 1 - Ĥ s / s ≥ 3 * Real.log (s - 1) / s := fun s hs ↦ by
  let a : 0 < s :=À
  rw [ge_iff_le, ϶ hs, ü a, sub_mul, ἶ _ a.ne']
  nlinarith [Ė (show 1 ≤ s - 1 by linarith [hs.1]), Κ 3]
end
section
open Real Set Filter Topology MeasureTheory
lemma ᾖ {k y₀ : ℝ → ℝ} (z : Continuous k) (w : Continuous y₀) :
    Continuous (Ἃ k y₀) ∧
    (∀ {s}, s ≤ 3 → Ἃ k y₀ s = y₀ s) ∧
    (∀ {s}, 3 ≤ s → Ἃ k y₀ s = y₀ 3 + ∫ x in (3 : ℝ)..s, k x * Ἃ k y₀ (x - 1)) ∧
    (∀ {s}, 3 < s → HasDerivAt (Ἃ k y₀) (k s * Ἃ k y₀ (s - 1)) s) ∧
    (∀ {s}, 3 ≤ s → HasDerivWithinAt (Ἃ k y₀) (k s * Ἃ k y₀ (s - 1)) (Ici s) s) := by
  let r : ∀ {y : ℝ → ℝ} {s : ℝ}, s ≤ 3 → ὘ k y₀ y s = y₀ s := fun c ↦ by simp [὘, Ϟ c, ę c]
  let o : ∀ {y : ℝ → ℝ} {s : ℝ}, 3 ≤ s → ὘ k y₀ y s = y₀ 3 + ∫ x in (3 : ℝ)..s, k x * y (x - 1) := fun c ↦ by
    simp [὘, ὰ c, ï c]
  let l : ∀ {y y' : ℝ → ℝ} {m : ℝ}, (∀ x ≤ m, y x = y' x) → ∀ {s}, s ≤ m + 1 → ὘ k y₀ y s = ὘ k y₀ y' s := fun {y y' m} h {s} c ↦ by
    rcases ě s 3 with v | v
    · rw [r v, r v]
    · rw [o v, o v]; congr 1; exact ê fun x hx ↦ by rw [Ā v] at hx; rw [h (x - 1) À]
  let u : ∀ (n : ℕ) {s : ℝ}, s ≤ n + 3 → Ὀ k y₀ (n + 1) s = Ὀ k y₀ n s := by
    intro n; induction n with
    | zero => intro s c; simp at c; exact r c
    | succ n ih => intro s c; exact l (m := n + 3) (fun _ hx ↦ ih hx) (by push_cast at c; grind)
  let g : ∀ {m n : ℕ}, m ≤ n → ∀ {s : ℝ}, s ≤ m + 3 → Ὀ k y₀ n s = Ὀ k y₀ m s := fun {m n} hmn {s} c ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, u _ À, ih]
  let f : ∀ {n : ℕ} {s : ℝ}, s ≤ n + 3 → Ἃ k y₀ s = Ὀ k y₀ n s := fun {n s} c ↦ by
    unfold Ἃ; rcases ě n ⌈s⌉₊ with h | h
    · exact g h c
    · exact (g h (Ñ (ϟ s))).symm
  let d : ∀ s, Ἃ k y₀ s = ὘ k y₀ (Ἃ k y₀) s := fun s ↦ by
    rw [f (n := ⌈s⌉₊ + 1) (Õ (ϟ s))]
    exact l (m := ⌈s⌉₊ + 3) (fun _ hx ↦ (f hx).symm) (Ñ (ϟ s))
  let e : ∀ n, Continuous (Ὀ k y₀ n) := by
    intro n; induction n with
    | zero => exact w
    | succ n ih =>
      let A : Continuous fun b ↦ ∫ x in (3 : ℝ)..b, k x * Ὀ k y₀ n (x - 1) :=
        intervalIntegral.continuous_primitive (fun a b ↦ (z.mul (ih.comp (ä 1))).intervalIntegrable a b) 3
      exact (w.comp (Ĺ.min è)).add (A.comp (Ĺ.max è))
  let q : Continuous (Ἃ k y₀) := continuous_iff_continuousAt.2 fun s ↦
    ((ş (e ⌈s⌉₊))).congr <| by
      filter_upwards [Iio_mem_nhds (show s < ⌈s⌉₊ + 3 by linarith [ϟ s])] with x hx; exact (f hx.le).symm
  let p : ∀ s, HasDerivAt (fun t ↦ y₀ 3 + ∫ x in (3 : ℝ)..t, k x * Ἃ k y₀ (x - 1)) (k s * Ἃ k y₀ (s - 1)) s := fun s ↦
    (((z.mul (q.comp (ä 1))).integral_hasStrictDerivAt 3 s).hasDerivAt).const_add _
  exact ⟨q, fun c ↦ by rw [d, r c], fun c ↦ by rw [d, o c],
    fun c ↦ ī (p _) (by filter_upwards [Ἂ c] with x hx; rw [d, o hx.out.le]),
    fun c ↦ (p _).hasDerivWithinAt.congr (fun _ hx ↦ by rw [d, o (Û c hx)]) (by rw [d, o c])⟩
lemma ő {f : ℝ → ℝ} {a₀ a : ℝ} (p : ContinuousOn f (Ici a))
    (b : ∀ x ∈ Icc a₀ a, 0 ≤ f x) (ha : 0 < f a)
    (n : ∀ s > a, (∀ x ∈ Icc a₀ s, 0 ≤ f x) → (∀ x ∈ Ico a s, 0 < f x) → 0 < f s) :
    ∀ s, a ≤ s → 0 < f s := by
  by_contra hcon; push Not at hcon
  set B := Ici a ∩ f ⁻¹' Iic 0
  let k : BddBelow B := ⟨a, fun _ hx ↦ hx.1⟩
  set t := sInf B
  let j : t ∈ B := (p.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).csInf_mem (let ⟨s, hs, hfs⟩ := hcon; ⟨s, hs, hfs⟩) k
  let o := j.2
  let e : a < t := lt_of_le_of_ne j.1 fun h ↦ by rw [← h] at o; grind
  let d : ∀ x ∈ Ico a t, 0 < f x := fun x hx ↦ by by_contra hx'; push Not at hx'; exact absurd hx.2 (ᾭ.2 (csInf_le k ⟨hx.1, hx'⟩))
  let m : ∀ x ∈ Icc a t, 0 ≤ f x := by
    let l := closure_Ico e.ne
    have := le_on_closure (f := fun _ ↦ (0 : ℝ)) (g := f) (fun x hx ↦ (d x hx).le) î (by rw [l]; exact p.mono Icc_subset_Ici_self)
    rwa [l] at this
  let q : ∀ x ∈ Icc a₀ t, 0 ≤ f x := fun x hx ↦ by
    rcases ě x a with c | c
    · exact b x ⟨hx.1, c⟩
    · exact m x ⟨c, hx.2⟩
  grind
def ϒ : ℝ → ℝ := Ἃ ϕ Ϗ
lemma Ϸ : Continuous ϕ ∧ Continuous Ϗ := by
  refine ⟨(Ĺ.max è).div (((Ĺ.max è).sub è).pow 2)
    fun x ↦ Ϲ 2 À, ?_⟩
  have b : Continuous fun s : ℝ ↦ max s 2 - 1 := (Ĺ.max è).sub è
  have a : ∀ s : ℝ, max s 2 - 1 ≠ 0 := fun s ↦À
  exact (è.div b a).sub (b.log a)
lemma Ĵ : Continuous ϒ ∧ (∀ {s}, s ≤ 3 → ϒ s = Ϗ s) ∧
    (∀ {s}, 3 < s → HasDerivAt ϒ (s / (s - 1) ^ 2 * ϒ (s - 1)) s) ∧
    (∀ {s}, 3 ≤ s → HasDerivWithinAt ϒ (s / (s - 1) ^ 2 * ϒ (s - 1)) (Ici s) s) := by
  obtain ⟨c, b, _, d, a⟩ := ᾖ Ϸ.1 Ϸ.2
  exact ⟨c, fun hs ↦ b hs, fun hs ↦ by simpa [ϒ, ϕ, ï hs.le] using d hs,
    fun hs ↦ by simpa [ϒ, ϕ, ï hs] using a hs⟩
lemma Ŕ : Continuous ñ ∧ (∀ {s}, s ≤ 3 → ñ s = 2 + Ϗ s) ∧
    (∀ {s}, 3 ≤ s → ñ s = ñ 3 - ∫ x in (3 : ℝ)..s, x / (x - 1) ^ 2 * ñ (x - 1)) ∧
    (∀ {s}, 3 < s → HasDerivAt ñ (-(s / (s - 1) ^ 2 * ñ (s - 1))) s) ∧
    (∀ {s}, 3 ≤ s → HasDerivWithinAt ñ (-(s / (s - 1) ^ 2 * ñ (s - 1))) (Ici s) s) := by
  obtain ⟨d, a, b, e, c⟩ := ᾖ (k := fun x ↦ -ϕ x) (y₀ := fun s ↦ 2 + Ϗ s)
    Ϸ.1.neg (è.add Ϸ.2)
  refine ⟨d, fun hs ↦ a hs, fun {s} hs ↦ ?_,
    fun hs ↦ by simpa [ñ, ϕ, ï hs.le, Ἶ] using e hs,
    fun hs ↦ by simpa [ñ, ϕ, ï hs, Ἶ] using c hs⟩
  rw [ñ, b hs, ← a ø, ← ñ, ὇, ← ἴ]; congr 1
  exact intervalIntegral.integral_congr fun x hx ↦ by rw [uIcc_of_le hs] at hx; simp [ϕ, max_eq_left hx.1, ñ, neg_mul]
lemma û : Continuous ñ := Ŕ.1
lemma Ÿ {s : ℝ} (a : s ≤ 2) : ñ s = 3 := by
  rw [Ŕ.2.1 Á]; simp [Ϗ, ę a]; exact Ç
lemma ύ {s : ℝ} (b : 2 ≤ s) (a : s ≤ 3) : ñ s = 2 + 1 / (s - 1) - log (s - 1) := by
  rw [Ŕ.2.1 a]; simp [Ϗ, ï b]; ring
lemma ᾎ : ñ 2 = 3 := Ÿ ø
lemma ἲ : ñ 3 = 5 / 2 - log 2 := by rw [ύ À ø]; grind
lemma ϖ {s : ℝ} (a : 3 < s) : HasDerivAt ñ (-(s / (s - 1) ^ 2 * ñ (s - 1))) s := Ŕ.2.2.2.1 a
lemma Ż {F : ℝ → ℝ} (a : Continuous F) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in (t - 1)..t, F x) (F t - F (t - 1)) t := by
  rw [    funext fun t ↦ (intervalIntegral.integral_interval_sub_left (a.intervalIntegrable _ _) (a.intervalIntegrable _ _)).symm]
  exact ((a.integral_hasStrictDerivAt 0 t).hasDerivAt).sub (HasDerivAt.comp_sub_const t 1 (a.integral_hasStrictDerivAt 0 (t - 1)).hasDerivAt)
lemma ἳ {g : ℝ → ℝ} {a : ℝ} (f : ContinuousOn g (Ici a)) (e : ∀ x, a < x → HasDerivAt g 0 x) {s : ℝ} (d : a ≤ s) : g s = g a := by
  rcases d.eq_or_lt with rfl | d
  · rfl
  · obtain ⟨c, _, b⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) d (f.mono Icc_subset_Ici_self) fun x hx ↦ e x hx.1
    rw [eq_div_iff (À: s - a ≠ 0), zero_mul] at b; grind
lemma ı {s : ℝ} (v : 3 ≤ s) :
    ((s - 1) ^ 2 - 1 / 2) * ñ s / s = ∫ x in (s - 1)..s, (1 - 1 / (2 * x ^ 2)) * ñ x := by
  set d : ℝ → ℝ := fun x ↦ (1 - 1 / (2 * max x 1 ^ 2)) * ñ x
  let e : Continuous d := (è.sub (è.div (è.mul ((Ĺ.max è).pow 2))
    fun x ↦ ᾈ ὏ (Ϲ 2 (Ŷ Ϥ (ð _ _)).ne'))).mul û
  set g : ℝ → ℝ := fun t ↦ ((t - 1) ^ 2 - 1 / 2) * ñ t / t - ∫ x in (t - 1)..t, d x
  let n : ContinuousOn g (Ici 3) :=
    (((ć (((Ĺ.sub è).pow 2).sub è)).mul (ć û)).div
      Ĕ fun x c ↦ by simp; grind).sub fun t _ ↦ (Ż e t).continuousAt.continuousWithinAt
  let o : ∀ t, 3 < t → HasDerivAt g 0 t := fun t ht ↦ by
    let q : t ≠ 0 :=À
    let r : t - 1 ≠ 0 :=À
    let p : HasDerivAt (fun x ↦ (x - 1) ^ 2 - 1 / 2) (2 * (t - 1)) t := ((((ą t).sub_const 1).pow 2).sub_const (1 / 2)).congr_deriv Ä
    refine Ă (((p.mul (ϖ ht)).div (ą t) q).sub (Ż e t)) ?_
    simp [d, ï (À: (1 : ℝ) ≤ t), ï (À: (1 : ℝ) ≤ t - 1), Pi.mul_apply]; grind
  let z : g 3 = 0 := by
    let b : ∫ x in (2 : ℝ)..3, d x = ∫ x in (2 : ℝ)..3, (1 - 1 / (2 * x ^ 2)) * (2 + (1 / (x - 1) - log (x - 1))) :=
      ê fun x c ↦ by
        rw [Ā À] at c
        simp only [d, ï (À: (1 : ℝ) ≤ x), ύ c.1 c.2]; ring
    let j : ∫ x in (2 : ℝ)..3, d x = 7 / 2 * (5 / 2 - log 2) / 3 := by
      rw [b, Ć
        (f := fun x ↦ ((x - 1) ^ 2 - 1 / 2) * (2 + (1 / (x - 1) - log (x - 1))) / x + x + 1 / (2 * (x - 1)))]
      · norm_num; ring
      · intro x c; rw [Ā À] at c
        let a : x - 1 ≠ 0 :=À
        let h : x ≠ 0 :=À
        let l := (ą x).sub_const 1
        let u : HasDerivAt (fun x ↦ 2 + (1 / (x - 1) - log (x - 1))) (-(x / (x - 1) ^ 2)) x := by
          have := ((l.inv a).sub (l.log a)).const_add 2
          convert this using 1 <;> (try with_reducible_and_instances rfl)
          · ext y; simp
          · grind
        let p : HasDerivAt (fun x ↦ (x - 1) ^ 2 - 1 / 2) (2 * (x - 1)) x := ((l.pow 2).sub_const (1 / 2)).congr_deriv Ä
        let w : HasDerivAt (fun x ↦ 2 * (x - 1)) 2 x := (l.const_mul 2).congr_deriv Ä
        refine ((((p.mul u).div (ą x) h).add (ą x)).add
          ((hasDerivAt_const x (1 : ℝ)).div w (ᾈ ὏ a))).congr_deriv ?_
        exact Í
      · refine ContinuousOn.intervalIntegrable ?_; rw [Ā À]
        intro x c; let a : x - 1 ≠ 0 :=À
        let h : 2 * x ^ 2 ≠ 0 := ᾈ ὏ (Ϲ 2 À)
        exact ((Ł.sub (Ł.div (Ł.mul (ώ.pow 2)) h)).mul
          (Ł.add ((Ł.div (ώ.sub Ł) a).sub ((ώ.sub Ł).log a)))).continuousWithinAt
    simp [g]; norm_num; rw [j, ἲ]; ring
  let m := (ἳ n o v).trans z
  let k : ∫ x in (s - 1)..s, d x = ∫ x in (s - 1)..s, (1 - 1 / (2 * x ^ 2)) * ñ x :=
    ê fun x c ↦ by rw [Ā À] at c; simp [d, ï (À: (1 : ℝ) ≤ x)]
  simp only [g, k] at m; grind
lemma ᾦ {s : ℝ} (hs : s ≤ 3) : -(1 / 2) ≤ Ϗ s ∧ Ϗ s ≤ 1 := by
  unfold Ϗ; set y := max s 2 - 1
  let a : 1 ≤ y :=À
  let b : y ≤ 2 :=À
  let h1 := (ϴ À).2 a
  let h2 := Ţ À b
  constructor <;> linarith [Ė a, é (Á:0 < y)]
lemma Τ {x : ℝ} (hx : 1 ≤ x) : 0 < 1 - 1 / (2 * x ^ 2) ∧ 1 - 1 / (2 * x ^ 2) ≤ 1 := by
  have : 1 / (2 * x ^ 2) ≤ 1 / 2 := Ţ Ç Â
  have : 0 < 1 / (2 * x ^ 2) :=Ã
  constructor <;> grind
lemma Į {g : ℝ → ℝ} (c : Continuous g) {a b : ℝ} (d : 0 < a) :
    ContinuousOn (fun x ↦ (1 - 1 / (2 * x ^ 2)) * g x) (Icc a b) :=
  (î.sub (î.div (î.mul (Ĕ.pow 2))
    fun x hx ↦ by have : 0 < x := Ŷ d hx.1; simp; grind)).mul (ć c)
lemma Œ (s : ℝ) : 0 < ñ s := by
  let b : ∀ {t}, t ≤ 3 → 0 < ñ t := fun d ↦ by rw [Ŕ.2.1 d]; exact Ñ ((ᾦ d).1)
  rcases ě s 3 with e | e
  · exact b e
  refine ő (f := ñ) (a₀ := 3) (a := 3) (ć û) (fun _ hx ↦ (b hx.2).le) (b ø) ?_ s e
  intro t d _ c
  let g : 0 < ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * ñ x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((Į û À).intervalIntegrable_of_Icc À)
      (fun x hx ↦ ὗ (Τ À).1 (by
        rcases ě x 3 with h | h
        · exact b h
        · exact c x ⟨h, hx.2⟩)) À
  rw [← ı d.le] at g
  by_contra h; push Not at h
  exact Ñ (div_nonpos_of_nonpos_of_nonneg (χ (Â: 0 ≤ (t - 1) ^ 2 - 1 / 2) h) (Á: 0 ≤ t))
lemma Ἱ {f : ℝ → ℝ} {a : ℝ} (e : AntitoneOn f (Iic a)) (d : AntitoneOn f (Ici a)) : Antitone f := fun s t hst ↦ by
  rcases ě t a with b | b
  · exact e (Û hst b) b hst
  rcases ě a s with c | c
  · exact d c b hst
  exact Û (d (le_refl a) b b) (e c (le_refl a) c)
lemma ŝ : Antitone ñ := by
  refine Ἱ (a := 3) (fun s hs t ht hst ↦ ?_) fun s hs t ht hst ↦ ?_
  · rw [Ŕ.2.1 hs, Ŕ.2.1 ht]; unfold Ϗ
    let h1 : 1 ≤ max s 2 - 1 :=À
    let h2 : max s 2 ≤ max t 2 := Ὢ hst ø
    grind [ì À (À:max s 2 - 1 ≤ max t 2 - 1),
      Ţ À (À:max s 2 - 1 ≤ max t 2 - 1)]
  · let c : ∀ a b, 2 ≤ a → 2 ≤ b → IntervalIntegrable (fun x ↦ x / (x - 1) ^ 2 * ñ (x - 1)) volume a b := fun a b ha hb ↦
      (((Ĕ.div ((Ĕ.sub î).pow 2) fun x (hx : 2 ≤ x) ↦ by simp; grind).mul
        (ć (û.comp (ä 1)))).mono fun x hx ↦ by
          rcases ě a b with h | h
          · rw [Ā h] at hx; exact Û ha hx.1
          · rw [uIcc_of_ge h] at hx; exact Û hb hx.1).intervalIntegrable
    rw [Ŕ.2.2.1 hs, Ŕ.2.2.1 ht, ← ř (c 3 s À À) (c s t À À)]
    have : 0 ≤ ∫ x in s..t, x / (x - 1) ^ 2 * ñ (x - 1) :=
      ῅ hst fun x hx ↦ þ (Ē À (ἕ _)) (Œ _).le
    grind
lemma ϸ (s : ℝ) : ñ s ≤ 3 := by
  rcases ě s 2 with h | h
  · rw [Ÿ h]
  · exact å (ŝ h) ᾎ
lemma ὜ {s : ℝ} (c : 3 ≤ s) : ñ s ≤ s / ((s - 1) ^ 2 - 1 / 2) * ñ (s - 1) := by
  let b : 0 < (s - 1) ^ 2 - 1 / 2 :=Â
  let a : ∫ x in (s - 1)..s, (1 - 1 / (2 * x ^ 2)) * ñ x ≤ ∫ _ in (s - 1)..s, ñ (s - 1) :=
    ă À ((Į û À).intervalIntegrable_of_Icc À)
      Ϻ fun x hx ↦ Û (Ú (Τ À).2 (Œ x).le) <| by
        rw [ᾥ]; exact ŝ hx.1
  rw [ἤ, ← ı c] at a; simp at a
  rw [Ŏ, ÿ b]; rw [ü À] at a; grind
lemma ὼ (s : ℝ) : |ϒ s| ≤ ñ s / 3 := by
  have j : ∀ {t}, t ≤ 3 → |ϒ t| ≤ ñ t / 3 := fun k ↦ by
    rw [Ĵ.2.1 k, Ŕ.2.1 k, ύ]; obtain ⟨N, M⟩ := ᾦ k; constructor <;> grind
  rcases ě s 3 with J | J
  · exact j J
  have n : ∀ {t}, 3 ≤ t → ϒ t = -t * ∫ x in (t - 1)..t, ϒ x / x ^ 2 := fun {t} k ↦ by
    set h : ℝ → ℝ := fun x ↦ ϒ x / max x 1 ^ 2
    have l : Continuous h := Ĵ.1.div ((Ĺ.max è).pow 2) fun x ↦ Ϲ 2 (Ŷ Ϥ (ð _ _)).ne'
    set g : ℝ → ℝ := fun u ↦ ϒ u / u + ∫ x in (u - 1)..u, h x
    have F : ContinuousOn g (Ici 3) :=
      (Ĵ.1.continuousOn.div Ĕ fun x b ↦ by simp; grind).add fun u _ ↦ (Ż l u).continuousAt.continuousWithinAt
    have H : ∀ u, 3 < u → HasDerivAt g 0 u := fun u hu ↦ by
      refine Ă (((Ĵ.2.2.1 hu).div (ą u) À).add (Ż l u)) ?_
      simp [h, ï (Á: (1 : ℝ) ≤ u), ï (Á: (1 : ℝ) ≤ u - 1)]; exact Å
    have C : g 3 = 0 := by
      have d : ∫ x in (2 : ℝ)..3, h x = ∫ x in (2 : ℝ)..3, (1 / (x - 1) - log (x - 1)) / x ^ 2 :=
        ê fun x b ↦ by
          rw [Ā À] at b
          simp [h, ï (À: (1 : ℝ) ≤ x), Ĵ.2.1 b.2, Ϗ, ï b.1]
      have m : ∫ x in (2 : ℝ)..3, h x = (1 + log 2) / 3 - 1 / 2 := by
        rw [d, Ć (f := fun x ↦ (1 + log (x - 1)) / x)]
        · exact Ç
        · intro x b; rw [Ā À] at b
          have e : x - 1 ≠ 0 :=À
          refine (((((ą x).sub_const 1).log e).const_add 1).div (ą x) À).congr_deriv ?_
          exact Í
        · refine ContinuousOn.intervalIntegrable ?_; rw [Ā À]
          intro x b; have e : x - 1 ≠ 0 :=À
          exact (((Ł.div (ώ.sub Ł) e).sub
            ((ώ.sub Ł).log e)).div (ώ.pow 2) Í).continuousWithinAt
      have o : ϒ 3 = 1 / 2 - log 2 := by rw [Ĵ.2.1 ø]; simp [Ϗ]; grind
      simp [g]; norm_num; rw [m, o]; ring
    have q := (ἳ F H k).trans C
    have z : ∫ x in (t - 1)..t, h x = ∫ x in (t - 1)..t, ϒ x / x ^ 2 :=
      ê fun x b ↦ by rw [Ā À] at b; simp [h, ï (À: (1 : ℝ) ≤ x)]
    simp [g, z] at q; field_simp at q; grind
  refine ᾯ <| ţ.1 <| ő (f := fun u ↦ ñ u / 3 - |ϒ u|) (a₀ := 2) (a := 3)
    (ć ((û.div_const 3).sub Ĵ.1.abs)) (fun _ b ↦ Α.2 (j b.2)) ?_ ?_ s J
  · have o : ϒ 3 = 1 / 2 - log 2 := by rw [Ĵ.2.1 ø]; simp [Ϗ]; grind
    rw [ἲ, o, abs_of_neg (Ñ (ϳ))]; exact Ñ (ϲ)
  intro t k A _
  have c : 0 < t :=À
  have D : 0 < (t - 1) ^ 2 - 1 / 2 :=Â
  have v : ∀ x ∈ Icc (t - 1) t, x ^ 2 ≠ 0 := fun x b ↦ Ϲ 2 À
  have L := (Ĵ.1.continuousOn.div (Ĕ.pow 2) v).abs
  have w := (ć (û.div_const 3)).div (Ĕ.pow 2) v
  have p : ContinuousOn (fun x ↦ 1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * ((1 - 1 / (2 * x ^ 2)) * ñ x)) (Icc (t - 1) t) :=
    î.mul (Į û À)
  have N : |ϒ t| ≤ t * ∫ x in (t - 1)..t, |ϒ x / x ^ 2| := by
    rw [n k.le, abs_mul, abs_neg, ᾣ c]
    exact Ø (intervalIntegral.abs_integral_le_integral_abs À) c.le
  have M : ∫ x in (t - 1)..t, |ϒ x / x ^ 2| ≤ ∫ x in (t - 1)..t, ñ x / 3 / x ^ 2 :=
    ă À (L.intervalIntegrable_of_Icc À) (w.intervalIntegrable_of_Icc À) fun x b ↦ by
      have y : 0 < x ^ 2 := pow_pos À 2
      rw [abs_div, ᾣ y]; exact ß (by linarith [A x ⟨by linarith [b.1], b.2⟩]) y.le
  have B : ∀ x, t - 1 < x → 0 < 1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * ((1 - 1 / (2 * x ^ 2)) * ñ x) - ñ x / 3 / x ^ 2 := fun x b ↦ by
    have E : 0 < x :=À
    have K : 1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * ((1 - 1 / (2 * x ^ 2)) * ñ x) - ñ x / 3 / x ^ 2 =
        ñ x * (x ^ 2 - 1 / 2 - ((t - 1) ^ 2 - 1 / 2)) / (3 * ((t - 1) ^ 2 - 1 / 2) * x ^ 2) := by
      generalize (t - 1) ^ 2 - 1 / 2 = r at D ⊢
      have := D.ne'; have := E.ne'; exact Å
    rw [K]; have : 0 < x ^ 2 - 1 / 2 - ((t - 1) ^ 2 - 1 / 2) :=Â
    have := Œ x; exact Ã
  have C : ∫ x in (t - 1)..t, ñ x / 3 / x ^ 2 < ∫ x in (t - 1)..t, 1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * ((1 - 1 / (2 * x ^ 2)) * ñ x) :=
    ς À w p
      (fun x b ↦ (ţ.1 (B x b.1)).le) ⟨t, ⟨by grind, ø⟩, ţ.1 (B t À)⟩
  rw [ĉ, ← ı k.le] at C
  have P : t * (1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * (((t - 1) ^ 2 - 1 / 2) * ñ t / t)) = ñ t / 3 := by
    generalize (t - 1) ^ 2 - 1 / 2 = r at D ⊢; have := D.ne'; have := c.ne'; exact Å
  have G := ŵ C c; rw [P] at G
  exact Ñ (Ø M c.le)
def Ϯ (s : ℝ) : ℝ := (ñ s + ϒ s) / 2
def ϯ (s : ℝ) : ℝ := (ñ s - ϒ s) / 2
def Ō (r : ℕ) (s : ℝ) : ℝ := if Even r then Ϯ s else ϯ s
lemma ŭ {r : ℕ} (a : Even r) : Ō r = Ϯ := by ext s; simp [Ō, a]
lemma ż {r : ℕ} (a : Odd r) : Ō r = ϯ := by ext s; simp [Ō, Ŧ.2 a]
lemma ἅ : Continuous Ϯ := (û.add Ĵ.1).div_const 2
lemma ἆ : Continuous ϯ := (û.sub Ĵ.1).div_const 2
lemma ᾏ (r : ℕ) : Continuous (Ō r) := by
  rcases Ἰ r with a | a
  · rw [ŭ a]; exact ἅ
  · rw [ż a]; exact ἆ
lemma ϋ {s : ℝ} (a : s ≤ 3) : ϯ s = 1 := by simp only [ϯ, Ŕ.2.1 a, Ĵ.2.1 a]; ring
lemma ᾐ (s : ℝ) : ñ s / 3 ≤ Ϯ s ∧ Ϯ s ≤ 2 * ñ s / 3 := by
  have := ύ.1 (ὼ s); unfold Ϯ; constructor <;> grind
lemma ᾑ (s : ℝ) : ñ s / 3 ≤ ϯ s ∧ ϯ s ≤ 2 * ñ s / 3 := by
  have := ύ.1 (ὼ s); unfold ϯ; constructor <;> grind
lemma ὣ (r : ℕ) (s : ℝ) : ñ s / 3 ≤ Ō r s ∧ Ō r s ≤ 2 * ñ s / 3 := by
  unfold Ō; split_ifs
  · exact ᾐ s
  · exact ᾑ s
lemma Μ (r : ℕ) (s : ℝ) : 0 < Ō r s := Ŷ (Ñ (Œ s)) (ὣ r s).1
lemma ᾒ (s : ℝ) : 0 < Ϯ s := by simpa [ŭ (⟨0, rfl⟩ : Even 0)] using Μ 0 s
lemma ᾓ (s : ℝ) : 0 < ϯ s := by simpa [ż odd_one] using Μ 1 s
lemma ϗ {s : ℝ} (a : 3 < s) : HasDerivAt ϯ (-(s / (s - 1) ^ 2 * Ϯ (s - 1))) s :=
  (((ϖ a).sub (Ĵ.2.2.1 a)).div_const 2).congr_deriv (by simp [Ϯ]; ring)
lemma Ϙ {s : ℝ} (e : 2 < s) : HasDerivAt Ϯ (-(s / (s - 1) ^ 2 * ϯ (s - 1))) s := by
  let a : ∀ x, 2 < x → x ≤ 4 → HasDerivAt (fun x ↦ 1 + (1 / (x - 1) - log (x - 1))) (-(x / (x - 1) ^ 2 * ϯ (x - 1))) x := fun x hx hx4 ↦ by
    rw [ϋ À, mul_one]
    let f := (ą x).sub_const 1
    let d : x - 1 ≠ 0 :=À
    have := ((f.inv d).sub (f.log d)).const_add 1
    convert this using 1 <;> (try with_reducible_and_instances rfl)
    · ext y; simp
    · grind
  let b : ∀ x, 2 ≤ x → x ≤ 3 → Ϯ x = 1 + (1 / (x - 1) - log (x - 1)) := fun x hx hx3 ↦ by
    simp [Ϯ, ύ hx hx3, Ĵ.2.1 hx3, Ϗ, ï hx]; ring
  rcases lt_trichotomy s 3 with c | rfl | c
  · exact ī (a s e À) (by filter_upwards [Ioo_mem_nhds e c] with x hx; exact b x hx.1.le hx.2.le)
  · let g : HasDerivWithinAt Ϯ (-(3 / (3 - 1) ^ 2 * ϯ (3 - 1))) (Iic 3) 3 :=
      (a 3 À À).hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards [inter_mem_nhdsWithin (Iic 3) (Ἂ (show (2 : ℝ) < 3 by grind)), self_mem_nhdsWithin] with x hx _; exact b x hx.2.out.le hx.1)
        (b 3 À ø)
    let h : HasDerivWithinAt Ϯ (-(3 / (3 - 1) ^ 2 * ϯ (3 - 1))) (Ici 3) 3 :=
      (((Ŕ.2.2.2.2 ø).add (Ĵ.2.2.2 ø)).div_const 2).congr_deriv (by simp [ϯ]; ring)
    have := g.union h; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · exact Ă (((ϖ c).add (Ĵ.2.2.1 c)).div_const 2) (by simp [ϯ]; ring)
lemma ϻ (r : ℕ) {t : ℝ} (b : (5 + (-1) ^ r) / 2 < t) :
    HasDerivAt (Ō (r + 1)) (-(Ō r (t - 1) * t / (t - 1) ^ 2)) t := by
  rcases Ἰ r with a | a
  · rw [ż a.add_one, ŭ a]; rw [a.neg_one_pow] at b; exact Ă (ϗ À) Ä
  · rw [ŭ a.add_one, ż a]; rw [a.neg_one_pow] at b; exact Ă (Ϙ À) Ä
lemma ᾧ : Antitone ϯ :=
  Ἱ (a := 3) (fun _ hs _ ht _ ↦ by rw [ϋ hs, ϋ ht])
    (὎ (convex_Ici 3) (ć ἆ)
      (fun x hx ↦ by rw [Ᾱ] at hx; exact (ϗ hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [Ᾱ] at hx; rw [(ϗ hx).deriv]
        exact ᾢ.2 (þ (Ē À (ἕ _)) (ᾒ _).le))
lemma ᾨ : Antitone Ϯ :=
  Ἱ (a := 2) (fun _ hs _ ht _ ↦ by
      let b : ∀ {u}, u ≤ 2 → Ϯ u = 2 := fun hu ↦ by simp [Ϯ, Ÿ hu, Ĵ.2.1 Á, Ϗ, ę hu]; exact Ç
      rw [b hs, b ht])
    (὎ (convex_Ici 2) (ć ἅ)
      (fun x hx ↦ by rw [Ᾱ] at hx; exact (Ϙ hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [Ᾱ] at hx; rw [(Ϙ hx).deriv]
        exact ᾢ.2 (þ (Ē À (ἕ _)) (ᾓ _).le))
lemma Ἢ : Tendsto ñ atTop (𝓝 0) := by
  let d : ∀ s, ñ s ≤ 3 * exp 5 * exp (-s) := fun s ↦ by
    let a : ∀ u, u ≤ 5 → ñ u ≤ 3 * exp 5 * exp (-u) := fun u b ↦ by
      have : 1 ≤ exp 5 * exp (-u) := by rw [← Ħ]; exact one_le_exp À
      exact Ó (ϸ u)
    let c : ∀ n : ℕ, ∀ u : ℝ, u ≤ n → ñ u ≤ 3 * exp 5 * exp (-u) := by
      intro n; induction n with
      | zero => intro u b; exact a u (by simp at b; grind)
      | succ n ih =>
        intro u b; rcases ě u 5 with e | e
        · exact a u e
        let g : 0 < (u - 1) ^ 2 - 1 / 2 :=Â
        let f : u / ((u - 1) ^ 2 - 1 / 2) ≤ exp (-1) := by
          rw [ü g, exp_neg, ← div_eq_inv_mul, ÿ (Ď 1)]; exact Ó (Η)
        exact Û (὜ À) <|
          (ķ f (ih (u - 1) (by push_cast at b; grind)) (Œ _).le (Ď _).le).trans_eq <| by
            rw [show -u = -1 + -(u - 1) by ring, Ħ]; ring
    exact c ⌈s⌉₊ s (ϟ s)
  exact ϝ ἁ (by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (3 * exp 5)) (fun s ↦ (Œ s).le) d
lemma ὥ : Tendsto Ϯ atTop (𝓝 0) :=
  ϝ ἁ (by simpa using (Ἢ.const_mul 2).div_const 3) (fun s ↦ (ᾒ s).le) fun s ↦ (ᾐ s).2
lemma ὦ : Tendsto ϯ atTop (𝓝 0) :=
  ϝ ἁ (by simpa using (Ἢ.const_mul 2).div_const 3) (fun s ↦ (ᾓ s).le) fun s ↦ (ᾑ s).2
end
section
open Real Set Filter Topology MeasureTheory
lemma ὁ {s : ℝ} (v : 3 ≤ s) : ñ (s - 1) < 4 * s ^ 2 * ñ s := by
  let c : ∀ u, 3 ≤ u → ñ (u - 1 / 2) ≤ 2 * (u - 1) ^ 2 / u * ñ u := fun u hu ↦ by
    let f : 0 < u :=À
    let l := Į û (a := u - 1) (b := u) À
    let k : ∀ a b, u - 1 ≤ a → a ≤ b → b ≤ u → IntervalIntegrable (fun x ↦ (1 - 1 / (2 * x ^ 2)) * ñ x) volume a b :=
      fun a b ha hab hb ↦ (l.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    let d := ř
      (k (u - 1) (u - 1 / 2) ø À À) (k (u - 1 / 2) u À À ø)
    let p : 0 ≤ ∫ x in (u - 1 / 2)..u, (1 - 1 / (2 * x ^ 2)) * ñ x :=
      ῅ À fun x hx ↦ (ὗ (Τ À).1 (Œ x)).le
    let t : (1 / 2) * ((1 - 1 / (2 * (u - 1) ^ 2)) * ñ (u - 1 / 2)) ≤
        ∫ x in (u - 1)..(u - 1 / 2), (1 - 1 / (2 * x ^ 2)) * ñ x := by
      have := ă (À: u - 1 ≤ u - 1 / 2) Ϻ
        (k _ _ ø À À) fun x hx ↦
          ķ (by linarith [Ţ (Â: 0 < 2 * (u - 1) ^ 2) (Ó (hx.1): 2 * (u - 1) ^ 2 ≤ 2 * x ^ 2)] : 1 - 1 / (2 * (u - 1) ^ 2) ≤ 1 - 1 / (2 * x ^ 2))
            (ŝ hx.2) (Œ _).le (Τ À).1.le
      rw [ἤ, smul_eq_mul] at this; grind
    let m := ı hu; rw [← d] at m
    let j : ((u - 1) ^ 2 - 1 / 2) * ñ (u - 1 / 2) / (2 * (u - 1) ^ 2) ≤ ((u - 1) ^ 2 - 1 / 2) * ñ u / u := by
      let r : u - 1 ≠ 0 :=À
      let e1 : (1 / 2) * ((1 - 1 / (2 * (u - 1) ^ 2)) * ñ (u - 1 / 2)) =
          ((u - 1) ^ 2 - 1 / 2) * ñ (u - 1 / 2) / (2 * (u - 1) ^ 2) :=Å
      grind
    rw [Ŋ Â f] at j
    rw [Ŏ, ÿ f]
    have : 0 < (u - 1) ^ 2 - 1 / 2 :=Â
    exact Â
  let e : 0 < s :=À
  let q := c s v; let g := Œ s
  rcases ě s (7 / 2) with h | h
  · let t := ϸ (s - 1); let p := ŝ (À: s - 1 / 2 ≤ 3); rw [ἲ] at p
    let n : 2 * (s - 1) ^ 2 / s ≤ s ^ 2 := (ü e).2 Â
    have := Ú n g.le; exact Ó (ϲ)
  · let o := c (s - 1 / 2) À; rw [show s - 1 / 2 - 1 / 2 = s - 1 by ring] at o
    let n : 2 * (s - 1 / 2 - 1) ^ 2 / (s - 1 / 2) < 2 * s := (ὑ À).2 À
    let w : 2 * (s - 1) ^ 2 / s < 2 * s := (ὑ e).2 À
    exact (Û o (Ø q (Ē Ã À))).trans_lt <|
      (mul_lt_mul' n.le (Ů w g) Ã À).trans_eq Ä
lemma ϓ (a : ℝ) {l : ℝ} (hl : l ≠ 0) :
    ∫ x in a..(a + 1), exp (-(l * (x - a))) = (1 - exp (-l)) / l := by
  rw [Ć (f := fun x ↦ -exp (-(l * (x - a))) / l)
    (fun x _ ↦ (((((ą x).sub_const a).const_mul l).neg).exp.neg.div_const l).congr_deriv (by simp; field_simp))
    ((Ê: Continuous fun x ↦ exp (-(l * (x - a)))).intervalIntegrable _ _)]
  exact Î
lemma Ϛ (r : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    Ō (r + 1) t * (t - 1) ^ 2 * log t / (Ō r (t - 1) * t) < 4 := by
  have hl4 : log 4 < 1.3863 := by rw [show (4 : ℝ) = 2 ^ 2 by grind, ἧ]; push_cast; exact Ñ (ϲ)
  have hlogM := fun u hu ↦ by
    refine ţ.1 <| ő (f := fun x ↦ 2 * (x / (x - 1) ^ 2) * ñ (x - 1) - log x * ñ x)
      (a₀ := 2) (a := 2)
      (((î.mul (Ĕ.div ((Ĕ.sub î).pow 2) fun x hx ↦
          Ϲ 2 Í)).mul
        (ć (û.comp (ä 1)))).sub
        ((ἦ.mono fun x hx ↦ by simp; grind).mul (ć û)))
      (fun x hx ↦ by obtain rfl : x = 2 := ᾉ hx.2 hx.1; rw [show (2 : ℝ) - 1 = 1 by grind, Ÿ À, ᾎ]; linarith [ϲ])
      (by rw [show (2 : ℝ) - 1 = 1 by grind, Ÿ À, ᾎ]; linarith [ϲ]) ?_ u hu
    intro x hx _ hpos; show 0 < _; rw [ţ]
    have hx0 : 0 < x :=À
    have hB := Œ (x - 1); have hlog0 : 0 ≤ log x := Ė À
    rcases ě x 3 with h3 | h3
    · rw [Ÿ (À:x - 1 ≤ 2)]
      have hl := (ì hx0 (À: x ≤ 4)).trans_lt hl4
      have hk : 3 / 4 ≤ x / (x - 1) ^ 2 := (ÿ Â).2 Â
      have := ϸ x; exact Â
    rcases ě x 4 with h4 | h4
    · have hl := (ì hx0 h4).trans_lt hl4; have hR := ὜ h3
      have hy : 4 ≤ (x - 1) ^ 2 :=Â
      have hr : 0 < (x - 1) ^ 2 - 1 / 2 :=À
      have key : log x * (x / ((x - 1) ^ 2 - 1 / 2)) < 2 * (x / (x - 1) ^ 2) := by
        rw [ἒ, ἒ, div_lt_div_iff₀ hr À]
        exact Ó (ŵ (Â: 1 < (2 - log x) * (x - 1) ^ 2) hx0)
      exact (Ø hR hlog0).trans_lt ((Ä: _ = log x * (x / ((x - 1) ^ 2 - 1 / 2)) * ñ (x - 1)).trans_lt (Ů key hB))
    set L₁ := log (x - 1) with hL₁; set l := L₁ / 2 with hl
    have hL₁1 : 1 < L₁ := by rw [hL₁, lt_log_iff_exp_lt À]; exact Ñ (Η)
    have hl0 : 0 < l :=À
    have hanti : AntitoneOn (fun z ↦ ñ z * exp (l * z)) (Icc (x - 1) x) := by
      have hd : ∀ z, 3 < z → HasDerivAt (fun z ↦ ñ z * exp (l * z))
          (-(z / (z - 1) ^ 2 * ñ (z - 1)) * exp (l * z) + ñ z * (exp (l * z) * l)) z :=
        fun z hz ↦ (ϖ hz).mul (((hasDerivAt_id z).const_mul l).exp.congr_deriv È)
      refine ὎ (convex_Icc _ _)
        (ć (û.mul (è.mul Ĺ).rexp))
        (fun z hz ↦ (hd z (by rw [Ὰ] at hz; grind)).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
      rw [Ὰ] at hz; rw [(hd z À).deriv]
      have hfz := hpos z ⟨by grind, hz.2⟩
      have hlz := ì À hz.1.le
      have hMz := Œ z
      have : l * ñ z < z / (z - 1) ^ 2 * ñ (z - 1) :=Â
      exact Ó (Ď (l * z))
    have hint : ((x - 1) ^ 2 - 1 / 2) * ñ x / x ≤ ñ (x - 1) * ((1 - exp (-l)) / l) := by
      rw [ı h3, ← ϓ (x - 1) hl0.ne', sub_add_cancel, ← ĉ]
      refine ă À
        ((Į û À).intervalIntegrable_of_Icc À)
        ((Ê: Continuous fun z ↦ ñ (x - 1) * exp (-(l * (z - (x - 1))))).intervalIntegrable _ _) fun z hz ↦ ?_
      have h := hanti ⟨ø, by grind⟩ hz hz.1; simp at h
      have hw := Τ (x := z) À; have hMz := Œ z
      rw [show ñ (x - 1) * exp (-(l * (z - (x - 1)))) = ñ (x - 1) * exp (l * (x - 1)) / exp (l * z) by
        rw [ĸ, ← exp_neg, Ζ, ← Ħ]; ring_nf, ÿ (Ď _)]
      exact Û (Ú (Ú hw.2 hMz.le) (Ď _).le) (by rwa [ᾥ])
    set q := exp l with hq
    have hq2 : q ^ 2 = x - 1 := by rw [hq, sq, ← Ħ, show l + l = L₁ by rw [hl]; ring, hL₁, ť À]
    have hq1 := one_lt_exp_iff.2 hl0
    have hq0 : 0 < q :=À
    have hLt : log x ≤ L₁ + 1 / q ^ 2 := by
      have := é (ϥ hx0 (À: (0 : ℝ) < x - 1))
      rw [Ť hx0.ne' À] at this
      have hne : x - 1 ≠ 0 :=À
      have e : x / (x - 1) - 1 = 1 / (x - 1) :=À
      rw [hq2]; grind
    have hr : 0 < (x - 1) ^ 2 - 1 / 2 :=Â
    have hMt : ñ x ≤ x / ((x - 1) ^ 2 - 1 / 2) * (ñ (x - 1) * ((1 - q⁻¹) / l)) := by
      rw [exp_neg] at hint; rw [Ŏ, ÿ hr]; rw [ü hx0] at hint; grind
    have key : log x * (x / ((x - 1) ^ 2 - 1 / 2) * ((1 - q⁻¹) / l)) < 2 * (x / (x - 1) ^ 2) := by
      have hy : (x - 1) ^ 2 = q ^ 4 :=À
      have hq4 : 0 < q ^ 4 - 1 / 2 :=À
      rw [show log x * (x / ((x - 1) ^ 2 - 1 / 2) * ((1 - q⁻¹) / l)) = x * (2 * (log x * (q - 1)) / (L₁ * q * (q ^ 4 - 1 / 2))) by
            rw [hy, hl]; field_simp,
          show 2 * (x / (x - 1) ^ 2) = x * (2 / q ^ 4) by rw [hy]; ring]
      refine ŵ ((div_lt_div_iff₀ Ã Ã).2 ?_) hx0
      have h1 := mul_le_mul_of_nonneg_right hLt (show 0 ≤ (q - 1) * q ^ 4 by have : 0 ≤ q - 1 := by grind
                                                                             positivity)
      have h2 : (L₁ + 1 / q ^ 2) * ((q - 1) * q ^ 4) = L₁ * (q - 1) * q ^ 4 + (q - 1) * q ^ 2 :=Å
      have hA : 0 < q ^ 4 - q / 2 :=Ó (Ů (one_lt_pow₀ hq1 (Ì: 3 ≠ 0)) hq0)
      have hB' : 0 < q ^ 2 * q * (q - 1) + q * (q - 1 / 2) := by
        have : 0 < q - 1 :=À
        have : 0 < q - 1 / 2 :=À
        exact Ã
      exact Ó (Ů hL₁1 hA)
    exact (Ø hMt hlog0).trans_lt ((Ä: _ = log x * (x / ((x - 1) ^ 2 - 1 / 2) * ((1 - q⁻¹) / l)) * ñ (x - 1)).trans_lt (Ů key hB))
  have h := hlogM t ht
  have ht0 : 0 < t :=À
  have hy : 0 < (t - 1) ^ 2 :=Â
  have hG := ὣ (r + 1) t; have hG' := ὣ r (t - 1)
  rw [ὑ (ὗ (Μ r _) ht0)]
  have h1 := Ú (Ú hG.2 hy.le) (Ė (À: (1 : ℝ) ≤ t))
  have ht1 : t - 1 ≠ 0 :=À
  have h2 := Ů h hy
  rw [show 2 * (t / (t - 1) ^ 2) * ñ (t - 1) * (t - 1) ^ 2 = 2 * t * ñ (t - 1) by field_simp] at h2
  exact Â
lemma ῂ : ∃ c : ℝ, ∀ (r : ℕ) (s : ℝ), 3 ≤ s →
    exp (-(s * log s) - s * log (log s) - c * s) ≤ Ō r s := by
  let F : ℝ → ℝ := fun s ↦ exp (-(s * log s + s * log (log s) + 2 * s))
  have k : ∀ x : ℝ, 3 ≤ x → 1 ≤ log x := fun x hx ↦ (ἔ À).2 (Ñ (Η))
  have J : ContinuousOn F (Ici 3) := by
    have n : ContinuousOn log (Ici 3) := ἦ.mono fun x hx ↦Í
    exact ((((Ĕ.mul n).add (Ĕ.mul (n.log fun x hx ↦ (Č À).ne'))).add
      (î.mul Ĕ)).neg).rexp
  have S : ∀ x, 3 ≤ x → F x ≤ 1 := fun x hx ↦ exp_le_one_iff.2 (ᾢ.2 (by
    have := Ė (k x hx)
    have := Ė (À: 1 ≤ x)
    have : 0 ≤ x :=À
    positivity))
  set κ := ñ 4 / 2
  have Έ := Œ 4
  have hκ0 : 0 < κ :=À
  have b : ∀ x ∈ Icc (3 : ℝ) 4, 0 < ñ x - κ * F x := fun x hx ↦ by
    have := S x hx.1; have := ŝ hx.2; dsimp [κ]; exact Â
  have hM : ∀ s, 3 ≤ s → κ * F s < ñ s := fun s hs ↦ by
    rcases ě s 4 with P | P
    · exact ţ.1 (b s ⟨hs, P⟩)
    refine ţ.1 <| ő (f := fun u ↦ ñ u - κ * F u) (a₀ := 3) (a := 4)
      ((ć û).sub (î.mul (J.mono fun x hx ↦ by simp at hx ⊢; grind)))
      (fun x hx ↦ (b x hx).le) (b 4 ⟨by grind, ø⟩) ?_ s P
    intro t ht N A; show 0 < _
    have j : ∀ x ∈ Ioo (t - 1) t, 0 < ñ x - κ * F x := fun x hx ↦ by
      rcases ě x 4 with h | h
      · exact b x ⟨by grind, h⟩
      · exact A x ⟨h, hx.2⟩
    have m : 0 < t :=À
    have W : 0 < (t - 1) ^ 2 - 1 / 2 :=Â
    have H : ContinuousOn (fun x ↦ (1 - 1 / (2 * x ^ 2)) * F x) (Icc (t - 1) t) :=
      (î.sub (î.div (î.mul (Ĕ.pow 2)) fun x hx ↦
        ᾈ ὏ (Ϲ 2 Í))).mul (J.mono fun x hx ↦ by simp; grind)
    have y : ContinuousOn (fun x ↦ (1 - 1 / (2 * x ^ 2)) * (κ * F x)) (Icc (t - 1) t) :=
      ((î (c := κ)).mul H).congr fun x _ ↦Î
    have G : ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * (κ * F x) < ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * ñ x := by
      refine ς À
        y (Į û À)
        (fun x hx ↦ ?_) ⟨t - 1 / 2, ⟨by grind, by grind⟩,
          ŵ (ţ.1 (j _ ⟨by grind, by grind⟩)) (Τ À).1⟩
      have Y := (Τ (x := x) À).1
      rcases hx.2.lt_or_eq with h | rfl
      · exact Ø (ţ.1 (j x ⟨hx.1, h⟩)).le Y.le
      · exact Ø (Α.1 (N x ⟨by grind, ø⟩)) Y.le
    rw [← ı À, ê
      (g := fun x ↦ κ * ((1 - 1 / (2 * x ^ 2)) * F x)) (fun x _ ↦ by simp; ring),
      ĉ] at G
    have C : F t ≤ t / ((t - 1) ^ 2 - 1 / 2) * ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * F x := by
      set L := log (t - 1) with ῌ; set l := L + log L + 3 with ῎; set o := 1 - 1 / (2 * (t - 1) ^ 2) with Ὲ
      have w := k (t - 1) À
      have E : 0 < l :=Ñ (Ė w)
      have M : o * (F t * exp l) * ((1 - exp (-l)) / l) ≤ ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * F x := by
        have d := ϓ (t - 1) E.ne'; rw [sub_add_cancel] at d
        rw [← d, ← ĉ]
        refine ă À
          ((Ê: Continuous fun x ↦ o * (F t * exp l) * exp (-(l * (x - (t - 1))))).intervalIntegrable _ _)
          (H.intervalIntegrable_of_Icc À) fun x hx ↦ ?_
        rw [Ζ]
        refine ķ (by linarith [Ţ (Â: 0 < 2 * (t - 1) ^ 2) (Ó (hx.1): 2 * (t - 1) ^ 2 ≤ 2 * x ^ 2)])
          ?_ (by dsimp [F]; positivity) (Τ À).1.le
        show F t * exp l * exp (-(l * (x - (t - 1)))) ≤ F x
        dsimp [F]; rw [← Ħ, ← Ħ, ģ]
        have p : 0 < x :=À
        have Ή : (t - x) * (1 + log x) ≤ t * log t - x * log x := by
          have := é (ϥ p m); rw [Ť p.ne' m.ne'] at this
          have : t * (x / t - 1) = x - t :=À
          exact Â
        have Q : L ≤ log x := ì À hx.1
        have ῍ : log L ≤ log (log x) := ì À Q
        have P : log (log x) ≤ log (log t) := ì À (ì p hx.2)
        have D : 0 ≤ t - x :=À
        grind [Ø Q D, Ø ῍ D,
          Ø P m.le, Ė w]
      have B : 1 ≤ o * (exp l * ((1 - exp (-l)) / l)) * (t / ((t - 1) ^ 2 - 1 / 2)) := by
        have U : exp l = (t - 1) * L * exp 3 := by rw [῎, Ħ, Ħ, ῌ, ť À, ť À]
        have T : 20 ≤ exp 3 := by
          have := Ľ À exp_one_gt_d9.le 3
          rw [← exp_nat_mul] at this; norm_num at this; exact Á
        have R := é (À: 0 < L)
        have q : l * (t - 1) ^ 2 ≤ t * (exp l - 1) := by
          rw [U]
          have Z : 20 * ((t - 1) * L) ≤ (t - 1) * L * exp 3 :=Ó (Ø T (Â: 0 ≤ (t - 1) * L))
          exact Ó (Ø w (Â: (0 : ℝ) ≤ (t - 1) ^ 2))
        have Ὴ : t - 1 ≠ 0 :=À
        have V : o / ((t - 1) ^ 2 - 1 / 2) = 1 / (t - 1) ^ 2 :=À
        have X : exp l * (1 - exp (-l)) = exp l - 1 := by rw [mul_sub, mul_one, ← Ħ]; simp
        have z : o * (exp l * ((1 - exp (-l)) / l)) * (t / ((t - 1) ^ 2 - 1 / 2)) = t * (exp l - 1) / (l * (t - 1) ^ 2) := by
          rw [← X, show o * (exp l * ((1 - exp (-l)) / l)) * (t / ((t - 1) ^ 2 - 1 / 2)) =
            o / ((t - 1) ^ 2 - 1 / 2) * (t * (exp l * (1 - exp (-l))) / l) by ring, V]; exact Å
        rw [z, ÿ (ὗ E À), ᾥ]; exact q
      exact Û (ή (Ď _).le B) <|
        (Ä: _ = t / ((t - 1) ^ 2 - 1 / 2) * (o * (F t * exp l) * ((1 - exp (-l)) / l))).trans_le
          (Ø M (Ē m.le W.le))
    have Ή : κ * F t ≤ t / ((t - 1) ^ 2 - 1 / 2) * (κ * ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * F x) :=
      (Ø C À).trans_eq Ä
    have Q := ŵ G (ϥ m W)
    have e : t / ((t - 1) ^ 2 - 1 / 2) * (((t - 1) ^ 2 - 1 / 2) * ñ t / t) = ñ t := by
      generalize (t - 1) ^ 2 - 1 / 2 = v at W ⊢; exact Å
    rw [e] at Q; grind
  set K := |log (κ / 3)| / 3
  refine ⟨2 + K, fun r s hs ↦ ?_⟩
  have d : exp (-(K * s)) ≤ κ / 3 :=
    (ģ.2 (by dsimp [K]; have : 0 ≤ |log (κ / 3)| := ι _; nlinarith [neg_le_abs (log (κ / 3))])).trans_eq (ť Ã)
  exact ö (by rw [← Ħ]; ring_nf : _ = exp (-(K * s)) * F s) <|
    (Û (Ú d (Ď _).le) À).trans (ὣ r s).1
end
section
open Real Set Filter Topology MeasureTheory
def Ű (y : ℝ) : ℝ := log y / log (log (3 * y)) ^ (11 / 5 : ℝ)
def č (s y : ℝ) : ℝ := (1 + s ^ 2 * log s ^ 5 / log y ^ 2) ^ (5 * s)
def Ļ : Bool → ℝ → ℝ | true, s => Ĥ s | false, s => Ķ s + max (3 - s) 0
def á : Bool → ℝ → ℝ | true => Ϯ | false => ϯ
def Ϧ : Bool → ℝ | true => 2 | false => 1
def ὂ : Bool → ℝ | true => 2 | false => 3
@[simp] lemma Ἀ (s : ℝ) : Ļ true s = Ĥ s := rfl
@[simp] lemma ῰s : á true = Ϯ := rfl
@[simp] lemma ῰p : á false = ϯ := rfl
lemma ἖ : ∀ (b : Bool) (s : ℝ), 0 ≤ Ļ b s
  | true, s => ϵ s
  | false, s => add_nonneg (Κ s) (ð _ _)
lemma ώ : ∀ b, Antitone (Ļ b)
  | true => ἃ
  | false => fun _ _ h => ŗ (Ἷ h) (Ὢ À ø)
lemma ϭ {s : ℝ} (k : 2 ≤ s) :
    IntegrableOn (fun t => max (3 - (t - 1)) 0 / (t - 1)) (Ioi s) ∧
      g 2 s = ∫ t in Ioi s, max (3 - (t - 1)) 0 / (t - 1) := by
  let h : ∀ t : ℝ, 4 ≤ t → max (3 - (t - 1)) 0 / (t - 1) = 0 := fun t ht ↦ by rw [ę À, ᾬ]
  rcases Ἑ s 4 with a | a
  · let c : EqOn (fun t ↦ max (3 - (t - 1)) 0 / (t - 1)) (fun t ↦ 3 / (t - 1) - 1) (Icc s 4) := fun t ht ↦ by
      have : 0 < t - 1 :=À
      simp [ï (À: 0 ≤ 3 - (t - 1))]; exact Å
    let b : ContinuousOn (fun t ↦ 3 / (t - 1) - 1) (Icc s 4) :=
      (î.div (Ĕ.sub î) fun t ht ↦ by simp; grind).sub î
    obtain ⟨e, d⟩ := ō a (((b.congr c).integrableOn_Icc).mono_set Ioc_subset_Icc_self) h
    refine ⟨e, ?_⟩
    rw [d, ê (c.mono (Ā a).subset),
      Ć (f := fun t ↦ 3 * log (t - 1) - t) (fun t ht ↦ by
        rw [Ā a] at ht
        let j : t - 1 ≠ 0 :=À
        exact (((((ą t).sub_const 1).log j).const_mul 3).sub (ą t)).congr_deriv Å)
      (b.mono (Ā a).subset |>.intervalIntegrable), ᾌ ⟨k, a⟩, Ť À À]
    norm_num; ring
  · obtain ⟨e, d⟩ := ō ø È fun t ht ↦ h t Á
    exact ⟨e, by rw [d, intervalIntegral.integral_same, ź a.le]⟩
lemma ϱ {s : ℝ} (a : 2 ≤ s) :
    IntegrableOn (fun t => Ļ false (t - 1) / (t - 1)) (Ioi s) := by
  simp [Ļ, add_div]; exact (Ŵ a).add (ϭ a).1
lemma ἡ {s : ℝ} (a : 2 ≤ s) :
    Ĥ s = ∫ t in Ioi s, Ļ false (t - 1) / (t - 1) := by
  simp [Ļ, add_div]
  rw [integral_add (Ŵ a) (ϭ a).1, ← (ϭ a).2, Ἕ a]
lemma Ἣ (s : ℝ) :
    Ļ false s = max (3 - s) 0 + ∫ t in Ioi (max s 3), Ĥ (t - 1) / (t - 1) := by
  let a : Ķ s = Ķ (max s 3) := by
    rcases ě s 3 with h | h
    · rw [ę h, Ἔ h]
    · rw [ï h]
  rw [Ļ, a, ἞ (ð _ _), add_comm]
lemma ὃ (b : Bool) : 2 ≤ ὂ b := by cases b <;> grind [ὂ]
lemma Ὤ (r : ℕ) : Ō (r + 2) = Ō r := by
  rcases Ἰ r with a | a
  · rw [ŭ a, ŭ (a.add Ì)]
  · rw [ż a, ż (a.add_even Ì)]
lemma ĕ : ∀ (b : Bool) (s : ℝ), 0 < á b s | true, s => ᾒ s | false, s => ᾓ s
lemma ἇ : ∀ b, Antitone (á b) | true => ᾨ | false => ᾧ
lemma Ἄ : ∀ (b : Bool) (s : ℝ), ñ s / 3 ≤ á b s ∧ á b s ≤ 2 * ñ s / 3
  | true, s => ᾐ s | false, s => ᾑ s
lemma Ἤ (b : Bool) (s : ℝ) : á b s ≤ 2 :=Ò ((Ἄ b s).2) (ϸ s)
lemma ń {s : ℝ} (a : s ≤ 3) : á false s = 1 := ϋ a
lemma Ὃ (b : Bool) {s t : ℝ} (k : ὂ b ≤ s) (h : s ≤ t) :
    ∫ u in s..t, á (!b) (u - 1) * u / (u - 1) ^ 2 = á b s - á b t := by
  let j : ∀ a, ὂ b ≤ a → IntegrableOn (fun u ↦ á (!b) (u - 1) * u / (u - 1) ^ 2) (Ioi a) ∧
      á b a = ∫ u in Ioi a, á (!b) (u - 1) * u / (u - 1) ^ 2 := fun a ha ↦ by
    let h2 := ὃ b
    let d : ContinuousWithinAt (fun u ↦ -á b u) (Ici a) a := by
      cases b
      · exact ἆ.neg.continuousWithinAt
      · exact ἅ.neg.continuousWithinAt
    let c : ∀ u ∈ Ioi a, HasDerivAt (fun u ↦ -á b u) (á (!b) (u - 1) * u / (u - 1) ^ 2) u := fun u hu ↦ by
      let g := ha.trans_lt hu
      cases b
      · exact (ϗ g).neg.congr_deriv Î
      · exact (Ϙ g).neg.congr_deriv Î
    let e : ∀ u ∈ Ioi a, 0 ≤ á (!b) (u - 1) * u / (u - 1) ^ 2 := fun u hu ↦ by
      have := ĕ (!b) (u - 1)
      have : 0 < u :=À
      exact Ã
    let f : Tendsto (fun u ↦ -á b u) atTop (𝓝 0) := by
      cases b
      · simpa [á] using ὦ.neg
      · simpa [á] using ὥ.neg
    exact ⟨integrableOn_Ioi_deriv_of_nonneg d c e f, by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg d c e f]; ring⟩
  obtain ⟨m, l⟩ := j s k
  rw [l, (j t (Û k h)).2, intervalIntegral.integral_Ioi_sub_Ioi m h]
lemma Ὕ : 3 / 2 < ñ 3 := by rw [ἲ]; exact Ñ (ϲ)
lemma ἟ (b g : Bool) {s : ℝ} (hs : 1 ≤ s) :
    Ļ b (s - 1) ≤ 48 * s ^ 2 * á g s := by
  let hK : Ķ 3 + 3 < 4 := by
    have := ὀ; have := Ὑ 4; have := ľ
    have : 0 < Ķ 3 + 3 :=Ñ (Κ 3)
    exact Â
  let hG := (Ἄ g s).1
  let hM : Ļ b (s - 1) ≤ ĥ (s - 1) := by
    cases b <;> simp [Ļ, ĥ] <;> linarith [Κ (s - 1), ϵ (s - 1), ð (3 - (s - 1)) 0]
  rcases ě 3 s with l | l
  · let c : ∀ x ∈ Icc (2 : ℝ) 3, ĥ x < 4 * ñ x := fun x hx ↦ by
      rw [Β hx.2, ϶ ⟨hx.1, by grind⟩, ύ hx.1 hx.2]
      let w : 0 < x - 1 :=À
      let r := Ė (Ñ (hx.1))
      have v : log (x - 1) < 1 := (log_lt_iff_lt_exp w).2 (Ò (hx.2) (exp_one_gt_d9))
      have : 0 < 1 / (x - 1) :=Ã
      exact Â
    have j : ∀ t, 2 ≤ t → ĥ t < 4 * ñ t := fun t ht ↦ by
      rcases ě t 3 with d | d
      · exact c t ⟨ht, d⟩
      refine ţ.1 <| ő (f := fun u ↦ 4 * ñ u - ĥ u) (a₀ := 2) (a := 3)
        (ć ((û.const_smul (4 : ℝ)).sub ŀ))
        (fun x hx ↦ (ţ.2 (c x hx)).le) (ţ.2 (c 3 ⟨by grind, ø⟩)) (fun u hu3 hnn _ ↦ ?_) t d
      let k : 0 < u :=À
      let m : 0 < u - 1 :=À
      let e : ∫ x in (u - 1)..u, ĥ x ≤ ∫ x in (u - 1)..u, 4 * ñ x :=
        ă À (ŀ.intervalIntegrable _ _)
          ((û.intervalIntegrable _ _).const_mul _) fun x hx ↦ by linarith [hnn x ⟨by linarith [hx.1], hx.2⟩]
      let q := ὚ hu3.le; rw [Ὓ, ŧ] at q
      rw [ĉ] at e
      let p : 0 < 1 - 1 / (2 * (u - 1) ^ 2) := by
        have : 1 / (2 * (u - 1) ^ 2) < 1 := (div_lt_one Â).2 Â; grind
      let h : (1 - 1 / (2 * (u - 1) ^ 2)) * ∫ x in (u - 1)..u, ñ x ≤ ((u - 1) ^ 2 - 1 / 2) * ñ u / u := by
        rw [← ĉ, ı hu3.le]
        exact ă À (û.intervalIntegrable _ _ |>.const_mul _)
          ((Į û À).intervalIntegrable_of_Icc À) fun x hx ↦
            Ú (by linarith [Ţ (Â: 0 < 2 * (u - 1) ^ 2) (Ó (hx.1): 2 * (u - 1) ^ 2 ≤ 2 * x ^ 2)]) (Œ x).le
      let hB : ∫ x in (u - 1)..u, ñ x ≤ (u - 1) ^ 2 * ñ u / u :=
        le_of_mul_le_mul_left (å h (show _ = (1 - 1 / (2 * (u - 1) ^ 2)) * ((u - 1) ^ 2 * ñ u / u) by
          have : u - 1 ≠ 0 :=À
          field_simp)) p
      let n := Œ u
      have o : (u - 1) * u⁻¹ < 1 := by rw [← ĸ, div_lt_one k]; grind
      have : 4 * ((u - 1) ^ 2 * ñ u / u) < (u - 1) * (4 * ñ u) := by
        rw [ĸ]; exact Ó (ὗ m n)
      exact Â
    have := j (s - 1) À; have := ὁ l; exact Â
  · let y := ἄ (À: (0 : ℝ) ≤ s - 1)
    rw [Β (s := 0) À, ὺ À, ῰a] at y
    have := ŝ l; have := Ὕ
    have : 1 ≤ s ^ 2 :=Â
    have : 24 ≤ 48 * s ^ 2 * á g s :=Â
    grind
end
section
open Real Set Filter Topology MeasureTheory
lemma Υ (L : ℝ) {t : ℝ} (a : 1 ≤ t) : 0 ≤ t ^ 2 * log t ^ 5 / L ^ 2 := by
  have := Ė a; exact Ã
def ὄ (L a t : ℝ) : ℝ := (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - a))
def ὾ (L a t : ℝ) : ℝ :=
  5 * log (1 + t ^ 2 * log t ^ 5 / L ^ 2) +
    5 * (t - a) * ((2 * t * log t ^ 5 + 5 * t * log t ^ 4) / L ^ 2) / (1 + t ^ 2 * log t ^ 5 / L ^ 2)
lemma ἗ (L a : ℝ) {t : ℝ} (e : 1 ≤ t) :
    HasDerivAt (ὄ L a) (ὄ L a t * ὾ L a t) t := by
  let b : 0 < t :=À
  let c : 0 < 1 + t ^ 2 * log t ^ 5 / L ^ 2 :=Ñ (Υ L e)
  let d : HasDerivAt (fun t ↦ t ^ 2 * log t ^ 5 / L ^ 2) ((2 * t * log t ^ 5 + 5 * t * log t ^ 4) / L ^ 2) t := by
    let h := ((hasDerivAt_pow 2 t).mul ((ἓ b.ne').pow 5)).div_const (L ^ 2)
    simp only [Pi.pow_apply, Pi.mul_apply] at h; exact Ă h À
  refine ((d.const_add 1).rpow (((ą t).sub_const a).const_mul 5) c).congr_deriv ?_
  dsimp [ὄ, ὾]; rw [rpow_sub_one c.ne']; grind
lemma ι {L a t b : ℝ} (ha : 0 ≤ a) (v : a ≤ 1) (l : exp 32 ≤ t) (h : t ≤ b)
    (hb : b ^ 2 * log b ^ 4 ≤ L ^ 2 / 160) :
    1 ≤ t ∧ 32 ≤ log t ∧ 0 ≤ ὾ L a t ∧ 4 * ὾ L a t ≤ log t - 1 ∧
      4 * ὾ L a t * (1 + 5 * (t ^ 2 * log t ^ 5 / L ^ 2)) ≤ 5 * (t ^ 2 * log t ^ 5 / L ^ 2) * log t := by
  let f : 1 ≤ t := ό (Ñ (œ (32 : ℝ))) l
  set u := log t
  let o : 32 ≤ u := (ἔ À).2 l
  let x : u ≤ log b := ì À h
  let h4 : t ^ 2 * u ^ 4 ≤ b ^ 2 * log b ^ 4 := by
    have : 0 ≤ u :=À
    gcongr
  let m : 0 < t ^ 2 * u ^ 4 := by
    have : 0 < u :=À
    have : 0 < t :=À
    exact Ã
  let w : 0 < L ^ 2 :=À
  set W := t ^ 2 * u ^ 4 / L ^ 2 with q
  let e : 0 ≤ W :=Ã
  let d : W ≤ 1 / 160 := by rw [ü w]; grind
  let k : t ^ 2 * u ^ 5 / L ^ 2 = W * u :=À
  let c : 0 ≤ (2 * t * u ^ 5 + 5 * t * u ^ 4) / L ^ 2 :=Ã
  let p : 0 ≤ W * u := þ e À
  let h1 : 0 ≤ log (1 + W * u) := Ė À
  let h2 : log (1 + W * u) ≤ W * u :=Ñ (é (À: 0 < 1 + W * u))
  let s : (t - a) * ((2 * t * u ^ 5 + 5 * t * u ^ 4) / L ^ 2) / (1 + W * u) ≤ W * (2 * u + 5) :=
    (Û (Ἠ (þ À c) À)
      (Ú (À: t - a ≤ t) c)).trans_eq (by rw [q]; ring)
  set E := ὾ L a t
  let j : 0 ≤ E := by
    have : 0 ≤ (t - a) * ((2 * t * u ^ 5 + 5 * t * u ^ 4) / L ^ 2) / (1 + W * u) :=
      Ē (þ À c) À
    change 0 ≤ 5 * log (1 + t ^ 2 * u ^ 5 / L ^ 2) + 5 * (t - a) * _ / (1 + t ^ 2 * u ^ 5 / L ^ 2)
    rw [k, Ζ 5, ᾝ]; grind
  let g : 4 * E ≤ W * (60 * u + 100) := by
    change 4 * (5 * log (1 + t ^ 2 * u ^ 5 / L ^ 2) + 5 * (t - a) * _ / (1 + t ^ 2 * u ^ 5 / L ^ 2)) ≤ _
    rw [k, Ζ 5 (t - a), ᾝ]; grind
  let n := Ø (Ú d (À: 0 ≤ u)) e
  let r := Ú d (À: 0 ≤ 60 * u + 100)
  refine ⟨f, o, j, by grind, ?_⟩
  rw [k]
  exact Û (Ú g À) Â
lemma Ņ {s : ℝ} (a : 1 ≤ s) (y : ℝ) : 0 < č s y :=
  İ (Ñ (Υ (log y) a)) _
lemma Ω {t : ℝ} (ht : exp 32 ≤ t) : 4 < t := by
  exact Ñ (œ (32 : ℝ))
lemma ῰k (r : ℕ) {y s b : ℝ} (v : exp 32 ≤ s) (n : s ≤ b)
    (J : b ^ 2 * log b ^ 4 ≤ log y ^ 2 / 160) :
    ∫ t in s..b, (1 + t ^ 2 * log t ^ 5 / log y ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) * t /
      (t - 1) ^ 2 < č s y * Ō (r + 1) s := by
  set L := log y
  let A := Ω v
  let h5 : (5 + (-1 : ℝ) ^ r) / 2 ≤ 3 := by
    rcases Ἰ r with w | w <;> rw [w.neg_one_pow] <;> grind
  set τ : ℝ → ℝ := fun t ↦ č t y * Ō (r + 1) t
  let hδg : ∀ t, č t y = ὄ L 0 t := fun t ↦ by dsimp [č, ὄ, L]; rw [ὓ]
  let hτd : ∀ t, 3 < t → HasDerivAt τ (ὄ L 0 t * ὾ L 0 t * Ō (r + 1) t +
      ὄ L 0 t * -(Ō r (t - 1) * t / (t - 1) ^ 2)) t := fun t e ↦ by
    let h := (἗ L 0 (À: 1 ≤ t)).mul (ϻ r À)
    rwa [show ὄ L 0 * Ō (r + 1) = τ from funext fun u ↦ by dsimp [τ, Pi.mul_apply]; rw [hδg]] at h
  let p : ContinuousOn (fun t ↦ ὄ L 1 t * Ō r (t - 1) * t / (t - 1) ^ 2) (Icc s b) :=
    Ź fun t e ↦
      ((((἗ L 1 À).continuousAt.mul
        ((ş (ᾏ r)).comp (ş (ä 1)))).mul
        ώ).div ((ş (ä 1)).pow 2) (Ϲ 2 À))
  let H := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun t ↦ -τ t) n
    (Ź fun t e ↦ (hτd t À).continuousAt.neg)
    (fun t e ↦ (hτd t À).neg.hasDerivWithinAt) p.integrableOn_Icc ?_
  · let hτb : 0 < τ b := ὗ (Ņ À y) (Μ _ _)
    simpa [τ, ὄ] using (À: (∫ t in s..b, ὄ L 1 t * Ō r (t - 1) * t / (t - 1) ^ 2) < τ s)
  intro t e
  obtain ⟨m, D, o, -, l⟩ := ι ø ᾇ (Û v e.1.le) e.2.le J
  set x := t ^ 2 * log t ^ 5 / L ^ 2; set E := ὾ L 0 t
  set K := Ō r (t - 1) * t / (t - 1) ^ 2 with q; set G := Ō (r + 1) t
  let z := Υ L m
  let k : 0 < K := ϥ (ὗ (Μ r _) À) (sq_pos_of_pos À)
  let C : G * log t < 4 * K := by
    let h := Ϛ r (À: 2 ≤ t)
    rw [ὑ (ὗ (Μ r _) À)] at h
    rw [q, ἒ, lt_div_iff₀ (Ó (e.1))]; grind
  let f : 0 < 1 + 5 * x :=À
  let F : E * G * (1 + 5 * x) ≤ 5 * x * K := by
    apply le_of_mul_le_mul_left (a := log t) _ À
    let h1 := Ú (Ø C.le o) f.le
    let h2 := Ú l k.le; grind
  let c : K / (1 + x) ^ 5 ≤ K - E * G :=
    (Ε k.le f (one_add_mul_le_pow À 5)).trans ((ü f).2 À)
  let B : 0 < (1 + x) ^ (5 * t) := İ À _
  let j : ὄ L 1 t = (1 + x) ^ (5 * t) / (1 + x) ^ 5 := by
    dsimp [ὄ]; rw [show 5 * (t - 1) = 5 * t - 5 by ring, rpow_sub À]; norm_cast
  show ὄ L 1 t * Ō r (t - 1) * t / (t - 1) ^ 2 ≤ -(ὄ L 0 t * E * G + ὄ L 0 t * -K)
  rw [j]; change _ ≤ -((1 + x) ^ (5 * (t - 0)) * E * G + (1 + x) ^ (5 * (t - 0)) * -K)
  simp only [ὓ]
  exact ö (show _ = (1 + x) ^ (5 * t) * (K / (1 + x) ^ 5) by rw [q]; ring) <|
    (Ø c B.le).trans_eq Ä
lemma Χ : AntitoneOn (fun t : ℝ => t ^ 2 / (t - 1) ^ 2) (Ioi 1) := by
  intro u hu v hv c
  let b : 0 < u - 1 :=À
  let a : 0 < v - 1 :=À
  let h : v / (v - 1) ≤ u / (u - 1) := (Ŋ a b).2 À
  simpa [← div_pow] using Ľ (Ē À a.le) h 2
lemma ϛ {f g : ℝ → ℝ} {S : Set ℝ} (c : AntitoneOn f S)
    (d : AntitoneOn g S) (a : ∀ t ∈ S, 0 ≤ f t) (b : ∀ t ∈ S, 0 ≤ g t) :
    AntitoneOn (fun t => f t * g t) S := fun u hu v hv huv =>
  ķ (c hu hv huv) (d hu hv huv) (b v hv) (a u hu)
lemma Ὄ (r : ℕ) {L s b : ℝ} (l : exp 32 ≤ s)
    (p : b ^ 2 * log b ^ 4 ≤ L ^ 2 / 160) :
    AntitoneOn (fun t => (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) *
      (t ^ 2 / (t - 1) ^ 2)) (Icc s b) := by
  let j : ∀ t ∈ Icc s b, 4 < t := fun t ht ↦ Ω (Û l ht.1)
  let h5 : (5 + (-1 : ℝ) ^ (r + 1)) / 2 ≤ 3 := by
    rcases Ἰ (r + 1) with k | k <;> rw [k.neg_one_pow] <;> grind
  let g : ∀ t ∈ Icc s b, HasDerivAt (fun t ↦ ὄ L 1 t * Ō r (t - 1))
      (ὄ L 1 t * (὾ L 1 t * Ō r (t - 1) - Ō (r + 1) (t - 2) * (t - 1) / (t - 2) ^ 2)) t := fun t ht ↦ by
    let n := ἗ L 1 (À: 1 ≤ t)
    let f := ϻ (r + 1) (t := t - 1) À
    rw [Ὤ, show t - 1 - 1 = t - 2 by ring] at f
    exact Ă (n.mul (f.comp_sub_const t 1)) Ä
  let hψ : AntitoneOn (fun t ↦ ὄ L 1 t * Ō r (t - 1)) (Icc s b) :=
    ᾜ (convex_Icc s b)
      (Ź fun t ht ↦ (g t ht).continuousAt)
      (fun t ht ↦ (g t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
        let a := interior_subset ht
        obtain ⟨d, -, -, hE, -⟩ := ι ᾇ ø (Û l a.1) a.2 p
        let m := j t a
        let o : log t - 1 ≤ log (t - 1) := by
          let c : 0 < t - 1 :=À
          let h := é (ϥ (À: (0 : ℝ) < t) c)
          rw [Ť À c.ne'] at h
          have : t / (t - 1) - 1 ≤ 1 := by rw [div_sub_one c.ne', ϴ c]; grind
          grind
        let hG : Ō r (t - 1) * log (t - 1) ≤ 4 * (Ō (r + 1) (t - 2) * (t - 1) / (t - 2) ^ 2) := by
          let h := Ϛ (r + 1) (t := t - 1) À
          rw [Ὤ, show t - 1 - 1 = t - 2 by ring, ὑ (ὗ (Μ _ _) À)] at h
          rw [ἒ, ÿ Â]; exact Á
        let e : 0 ≤ ὄ L 1 t := (İ (Ñ (Υ L d)) _).le
        exact χ e (sub_nonpos.2 (Ó (Μ r (t - 1))))
  exact ϛ hψ (Χ.mono fun t ht ↦ show (1 : ℝ) < t by grind)
    (fun t ht ↦ þ (İ (by linarith [Υ L (Ñ (j t ht): (1 : ℝ) ≤ t)]) _).le (Μ _ _).le)
    (fun t _ ↦ by positivity)
lemma Ĉ : Tendsto (fun y : ℝ => log (log (3 * y))) atTop atTop :=
  Ī.comp (Ī.comp (tendsto_id.const_mul_atTop À))
lemma ᾗ : Tendsto Ű atTop atTop := by
  let d : Tendsto (fun y ↦ log (3 * y)) atTop atTop :=
    Ī.comp (tendsto_id.const_mul_atTop À)
  let e := (isLittleO_log_rpow_rpow_atTop (11 / 5 : ℝ) (À: (0 : ℝ) < 1 / 2)).bound Ϥ
  let a : ∀ᶠ y in atTop, log (3 * y) ^ (1 / 2 : ℝ) / 2 ≤ Ű y := by
    filter_upwards [d.eventually e, d.eventually (í (exp 1)),
      d.eventually (í (2 * log 3)), ζ 1] with y h1 h2 h3 hy
    simp only [ᾥ] at h1 h2 h3
    let b : 0 < log (3 * y) :=Ñ (Ď 1)
    let hℓ : 1 ≤ log (log (3 * y)) := (ἔ b).2 h2
    rw [š (rpow_nonneg À _), š (rpow_nonneg b.le _)] at h1
    rw [Ű, show log y = log (3 * y) - log 3 by rw [ś À À]; ring,
      ÿ (İ À _)]
    let c : log (3 * y) ^ (1 / 2 : ℝ) * log (3 * y) ^ (1 / 2 : ℝ) = log (3 * y) := by
      rw [← rpow_add b]; exact Ç
    exact Û (Ø h1 Ã) <|
      (by rw [Ŏ, c] : _ = log (3 * y) / 2).trans_le À
  exact tendsto_atTop_mono' atTop a
    (((ᾲ (À: (0 : ℝ) < 1 / 2)).comp d).atTop_div_const ϣ)
lemma Ν : ∃ k : ℝ, ∀ y ≥ k, 1 < y ∧ exp 32 ≤ Ű y ∧
    Ű y ^ 2 * log (Ű y) ^ 4 ≤ log y ^ 2 / 160 ∧ 2 ≤ y ^ (1 / Ű y) := by
  let a : ∀ᶠ y in atTop, log (log (3 * y)) ^ (-(2 / 5 : ℝ)) ≤ 1 / 160 :=
    ((tendsto_rpow_neg_atTop (À: (0 : ℝ) < 2 / 5)).comp
      Ĉ).eventually (ᾳ À)
  obtain ⟨k, f⟩ := Ŝ.1 (a.and ((ᾗ.eventually
    (í (exp 32))).and ((Ĉ.eventually
      (í 1)).and (ζ 1))))
  refine ⟨k, fun y hy ↦ ?_⟩
  obtain ⟨o, m, p, n⟩ := f y hy
  set ℓ := log (log (3 * y)); set L := log y
  let b : 0 < L := Č n
  let hℓ0 : 0 < ℓ :=À
  let hξ1 : 1 ≤ Ű y := ό (Ñ (œ (32 : ℝ))) m
  let l : 1 ≤ ℓ ^ (11 / 5 : ℝ) := one_le_rpow p À
  refine ⟨n, m, ?_, ?_⟩
  · let d : L ≤ log (3 * y) := by rw [ś À À]; linarith [Ė (À: (1 : ℝ) ≤ 3)]
    let cξ : log (Ű y) ≤ ℓ := ì À (Û (Ἠ b.le l) d)
    let cξ0 : 0 ≤ log (Ű y) := Ė hξ1
    let g : Ű y ^ 2 / L ^ 2 = (ℓ ^ (22 / 5 : ℝ))⁻¹ := by
      let j : (ℓ ^ (11 / 5 : ℝ)) ^ 2 = ℓ ^ (22 / 5 : ℝ) := by rw [← Ἴ, ← rpow_mul hℓ0.le]; grind
      change (L / ℓ ^ (11 / 5 : ℝ)) ^ 2 / L ^ 2 = _; rw [div_pow, j]; field_simp [b.ne']
    let e : Ű y ^ 2 * log (Ű y) ^ 4 / L ^ 2 ≤ ℓ ^ (-(2 / 5 : ℝ)) := by
      calc _ = log (Ű y) ^ 4 * (Ű y ^ 2 / L ^ 2) := by ring
        _ ≤ ℓ ^ 4 * (ℓ ^ (22 / 5 : ℝ))⁻¹ := by rw [g]; gcongr
        _ = ℓ ^ (-(2 / 5 : ℝ)) := by rw [← Ἴ, ← rpow_neg hℓ0.le, ← rpow_add hℓ0]; grind
    have := Û e o
    rwa [ü Ã, Ŏ, ᾥ] at this
  · rw [ũ À, Ű, mul_one_div, ὸ b.ne']
    exact Û (Ñ (exp_one_gt_d9): (2 : ℝ) ≤ exp 1) (ģ.2 l)
end
section
open Real Filter Asymptotics Topology MeasureTheory Finset intervalIntegral
open scoped Chebyshev
def Ġ : Prop :=
  ∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
    (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))
def ΢κ : ℝ := by
  classical
  exact min (if h : Ġ then h.choose else 1) (1 / 2)
lemma ΢κ_pos : 0 < ΢κ := by
  classical
  unfold ΢κ; refine lt_min ?_ À
  split_ifs with h
  · exact h.choose_spec.1
  · exact Ϥ
def ù (x : ℝ) : ℝ := exp (-΢κ * √(log x))
lemma ġ (x : ℝ) : 0 < ù x := Ď _
lemma ὿ (x : ℝ) : 0 ≤ ù x := (ġ x).le
lemma ᾀ (x : ℝ) : ù x ≤ 1 :=
  exp_le_one_iff.2 (by rw [Ἶ]; exact ᾢ.2 (þ ΢κ_pos.le (ῇ _)))
lemma ž {x y : ℝ} (b : 0 < x) (a : x ≤ y) : ù y ≤ ù x :=
  ģ.2 (by rw [Ἶ, Ἶ, neg_le_neg_iff]; exact Ø (sqrt_le_sqrt (ì b a)) ΢κ_pos.le)
lemma Ἲ : Tendsto ù atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_sqrt_atTop.comp Ī).const_mul_atTop_of_neg (neg_lt_zero.2 ΢κ_pos))
lemma Ὅ {x : ℝ} (c : 2 ≤ x) : x⁻¹ ≤ ù x := by
  let a : 0 < x :=À
  let hL : 1 / 4 ≤ log x :=Ò (ϳ) (ì Ç c)
  let hs : 1 / 2 ≤ √(log x) := (le_sqrt À À).2 À
  rw [← ť (inv_pos.2 a), ù, log_inv]
  refine ģ.2 ?_
  let hκ : ΢κ ≤ 1 / 2 := by classical unfold ΢κ; exact Ἁ _ _
  let b : ΢κ * √(log x) ≤ √(log x) * √(log x) :=Ó (ῇ (log x))
  rw [ὕ À] at b; grind
lemma ᾁ (a : Ġ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 2, |Chebyshev.theta x - x| ≤ C * x * ù x := by
  classical
  let hκc : ΢κ ≤ a.choose := by unfold ΢κ; rw [dif_pos a]; exact min_le_left _ _
  let hκh : ΢κ ≤ 1 / 2 := by unfold ΢κ; exact Ἁ _ _
  obtain ⟨l, n⟩ := isBigO_iff.1 a.choose_spec.2
  obtain ⟨X, z⟩ := Ŝ.1 n
  set C := max l 0; set f := max (max X 1) 2
  refine ⟨max (C + 24) (ù f)⁻¹, Û (Û (ð l 0) (À: C ≤ C + 24)) (ē _ _), fun x hx ↦ ?_⟩
  let b : 0 < x :=À
  let hE := ġ x
  rcases Ἑ f x with e | e
  · let g : 1 ≤ x := by grind
    let h := z x (Û (ē X 1) (Û (ē _ 2) e))
    simp only [Pi.sub_apply, id, norm_eq_abs, norm_mul, ᾣ b, abs_exp] at h
    let j : exp (-a.choose * log x ^ ((1 : ℝ) / 2)) ≤ ù x := by
      rw [ù, ← sqrt_eq_rpow]
      exact ģ.2 (by rw [Ἶ, Ἶ, neg_le_neg_iff]; exact Ú hκc (ῇ _))
    let s : |Chebyshev.psi x - x| ≤ C * x * ù x :=
      (Û h (Ú (ē l 0) Ã)).trans <|
        (Ø (Ø j b.le) (ð l 0)).trans_eq Ä
    let v : √x * log x ≤ 12 * x * ù x := by
      set L := log x with d
      let y := Ė g
      let q : √x = exp (L / 2) := (sqrt_eq_iff_mul_self_eq b.le (Ď _).le).2 (by rw [← Ħ, add_halves, d, ť b])
      let p : x = exp (L / 2) * exp (L / 2) :=À
      let w : L ≤ 4 * exp (L / 4) :=Ñ (œ (L / 4))
      let t : ΢κ * √L ≤ L / 4 + 1 / 4 := by nlinarith [ῇ L, ὕ y, ἕ (√L - 1)]
      let k : exp (΢κ * √L) ≤ 3 * exp (L / 4) :=
        (ģ.2 t).trans <| ö (Ħ _ _) <|
          (Ø (Û (ģ.2 (Ç: (1 / 4 : ℝ) ≤ 1)) (Ñ (Η))) (Ď _).le).trans_eq (Ϩ _ _)
      let r : L * exp (΢κ * √L) ≤ 12 * exp (L / 2) :=
        (ķ w k (Ď _).le À).trans_eq (by rw [show 4 * exp (L / 4) * (3 * exp (L / 4)) = 12 * (exp (L / 4) * exp (L / 4)) by ring, ← Ħ]; ring_nf)
      let o : ù x * exp (΢κ * √L) = 1 := by rw [ù, ← Ħ, ← d]; simp
      exact (show √x * L = √x * ù x * (L * exp (΢κ * √L)) by
        rw [show √x * ù x * (L * exp (΢κ * √L)) = √x * L * (ù x * exp (΢κ * √L)) by ring, o, mul_one]).trans_le <|
        (Ø r Ã).trans_eq (by rw [q, p]; ring)
    let t := Chebyshev.psi_sub_theta_le (x := x) g
    let k := Chebyshev.theta_le_psi x
    let u : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
      rw [ύ]; constructor <;> grind
    exact Û (Û u (À: _ ≤ (C + 24) * x * ù x)) (by gcongr; exact ē _ _)
  · let m : log 4 < 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ἧ]; push_cast; linarith [ϲ]
    let k : |Chebyshev.theta x - x| ≤ x := ύ.2 ⟨by linarith [Chebyshev.theta_nonneg x], by nlinarith [Chebyshev.theta_le_log4_mul_x b.le]⟩
    let r := ž b e.le
    exact Û (å k (by have := (ġ f).ne'; field_simp : x = (ù f)⁻¹ * x * ù f)) <|
      (Ø r (by have := ġ f; positivity)).trans (by gcongr; exact ð _ _)
lemma ο {T g : ℝ → ℝ} {a : ℝ}
    (h : ∀ x y, a ≤ x → x ≤ y → |T y - T x| ≤ g x) (f : Tendsto g atTop (𝓝 0)) :
    ∃ c, ∀ x ≥ a, |T x - c| ≤ g x := by
  set u : ℕ → ℝ := fun n ↦ T (a + n)
  let k : CauchySeq u := Metric.cauchySeq_iff'.2 fun ε hε ↦ by
    obtain ⟨X, j⟩ := Ŝ.1 (f.eventually (eventually_lt_nhds hε))
    obtain ⟨N, e⟩ := exists_nat_ge (X - a)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    let b : (N : ℝ) ≤ n :=Ð (hn)
    exact (h _ _ È À).trans_lt (j _ À)
  obtain ⟨c, d⟩ := cauchySeq_tendsto_of_complete k
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [abs_sub_comm]
  refine le_of_tendsto (d.sub_const _).abs ?_
  obtain ⟨N, e⟩ := exists_nat_ge (x - a)
  filter_upwards [í N] with n hn
  let b : (N : ℝ) ≤ n :=Ð (hn)
  exact h x (a + n) hx À
def S (x : ℝ) : ℝ := ∑ p ∈ Ý (⌊x⌋₊ + 1), (p : ℝ)⁻¹
lemma ἣ (x : ℝ) : S x = ∑ k ∈ range (⌊x⌋₊ + 1), if k.Prime then (k : ℝ)⁻¹ else 0 := by
  rw [S, Ý, show ⌈(⌊x⌋₊ : ℝ) + 1⌉₊ = ⌊x⌋₊ + 1 by exact_mod_cast Ὡ _, Nat.primesBelow, Š]
lemma ᾩ (B : Ġ) : ∃ c₅ C : ℝ, ∀ x ≥ 2, |S x - log (log x) - c₅| ≤ C * ù x := by
  obtain ⟨C, J, P⟩ := ᾁ B
  let hκ := ΢κ_pos
  let n : ∀ t : ℝ, 2 ≤ t → 1 / 2 ≤ log t := fun t b ↦Ò (ϳ) (ì Ç b)
  let W : ∀ x y, 2 ≤ x → x ≤ y → |(S y - log (log y)) - (S x - log (log x))| ≤ (4 * C + 12 * C / ΢κ) * ù x := fun x y hx hxy ↦ by
    let j : ∀ t ∈ Set.Icc x y, 1 < t := fun t b ↦À
    let e : ∀ t ∈ Set.Icc x y, HasDerivAt (fun t ↦ (t * log t)⁻¹) (-((log t + 1) / (t * log t) ^ 2)) t := fun t b ↦ by
      let m := j t b
      let u : t ≠ 0 :=À
      exact Ă (((hasDerivAt_id t).mul (ἓ u)).inv (ᾈ u (Č m).ne')) (by simp [u]; ring)
    let s : ContinuousOn (fun t ↦ (log t + 1) / (t * log t) ^ 2) (Set.Icc x y) := by
      let v : ContinuousOn log (Set.Icc x y) := ἦ.mono fun t b ↦Í
      exact ContinuousOn.div Ê Ê fun t b ↦ by
        have := Č (j t b)
        have : 0 < t :=À
        exact Ã
    let d := sum_mul_eq_sub_sub_integral_mul (fun k ↦ if (ϙ k) then log k else 0) (f := fun t ↦ (t * log t)⁻¹)
      À hxy (fun t b ↦ (e t b).differentiableAt)
      (s.neg.integrableOn_Icc.congr_fun (fun t b ↦ ((e t b).deriv).symm) measurableSet_Icc)
    let L : S y - S x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ((k : ℝ) * log k)⁻¹ * (if (ϙ k) then log k else 0) := by
      rw [ἣ, ἣ, ← sum_Ico_eq_sub _ Ë, ᾿]
      refine ď rfl fun k _ ↦ ?_
      split_ifs with Y
      · have : 0 < log k := Č (Ð (Y.one_lt)); exact Å
      · simp
    let F : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, (if (ϙ k) then log k else 0) = θ t := fun t ↦ by rw [Chebyshev.theta_eq_sum_Icc, Š]
    rw [← L] at d; simp only [F] at d
    rw [ᾃ measurableSet_Ioc (g := fun t ↦ -((log t + 1) / (t * log t) ^ 2) * θ t)
      (fun t b ↦ by rw [(e t (Set.Ioc_subset_Icc_self b)).deriv]), ← ϩ hxy] at d
    let l : ContinuousOn (fun t ↦ (log t + 1) / (t * log t) ^ 2) (Set.uIcc x y) := by rwa [Ā hxy]
    let G := (Chebyshev.theta_mono.intervalIntegrable (μ := volume)).continuousOn_mul l
    let z : IntervalIntegrable (fun t ↦ (log t + 1) / (t * log t) ^ 2 * t) volume x y :=
      (æ (Ĕ.mono (Set.subset_univ _))).continuousOn_mul l
    let p : ∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * (θ t - t) =
        (∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * θ t) - ∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * t := by
      rw [← integral_sub G z]; exact ê fun t _ ↦Ä
    let A : ∫ t in x..y, -((log t + 1) / (t * log t) ^ 2) * θ t = -∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * θ t := by
      rw [← ἴ]; exact ê fun t _ ↦Ä
    let w : ∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * t = (log (log y) - (log y)⁻¹) - (log (log x) - (log x)⁻¹) :=
      Ć (fun t b ↦ by
        let m := j t (by rwa [Ā hxy] at b)
        let u : t ≠ 0 :=À
        let R := (Č m).ne'
        exact Ă (((ἓ u).log R).sub ((ἓ u).inv R)) À) z
    let H : (y * log y)⁻¹ * y = (log y)⁻¹ := by
      have : y ≠ 0 :=À
      exact Å
    let E : (x * log x)⁻¹ * x = (log x)⁻¹ := by
      have : x ≠ 0 :=À
      exact Å
    let K : (S y - log (log y)) - (S x - log (log x)) =
        (y * log y)⁻¹ * (θ y - y) - (x * log x)⁻¹ * (θ x - x) + ∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * (θ t - t) := by
      rw [A] at d; rw [p, w]; linear_combination d - E + H
    rw [K]
    let Z : ∀ t, x ≤ t → |(t * log t)⁻¹ * (θ t - t)| ≤ 2 * C * ù x := fun t hxt ↦ by
      let b := Û hx hxt
      let M : 0 < t :=À
      let Ὲ := n t b; let N := ġ t
      rw [abs_mul, ᾣ (inv_pos.2 Ã)]
      exact Û (å (Ø (P t b) Ã) (Å: _ = C * ù t / log t)) <|
        ((ü À).2 (Ó (þ J N.le): C * ù t ≤ 2 * C * ù t * log t)).trans (by gcongr; exact ž À hxt)
    let q : ContinuousOn (fun t ↦ ù t * (-΢κ * (t⁻¹ / (2 * √(log t))))) (Set.uIcc x y) := by
      rw [Ā hxy]
      let v : ContinuousOn log (Set.Icc x y) := ἦ.mono fun t b ↦Í
      unfold ù
      exact ContinuousOn.mul Ê (ContinuousOn.mul Ê
        (ContinuousOn.div (continuousOn_inv₀.mono fun t b ↦ by simp; grind) Ê
          fun t b ↦ by have := sqrt_pos.2 (Č (j t b)); grind))
    let o := q.intervalIntegrable (μ := volume)
    let r : ∫ t in x..y, -(12 * C / ΢κ) * (ù t * (-΢κ * (t⁻¹ / (2 * √(log t))))) = 12 * C / ΢κ * (ù x - ù y) := by
      rw [ĉ, Ć (f := ù) (fun t b ↦ by
        let m := j t (by rwa [Ā hxy] at b)
        exact (((ἓ À).sqrt (Č m).ne').const_mul (-΢κ)).exp) o]; ring
    let Q : |∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * (θ t - t)| ≤ 12 * C / ΢κ * ù x := by
      rw [← norm_eq_abs]
      refine (norm_integral_le_of_norm_le hxy (ae_of_all _ fun t b ↦ ?_) (o.const_mul (-(12 * C / ΢κ)))).trans ?_
      · rw [norm_eq_abs]
        let D : 2 ≤ t :=À
        let M : 0 < t :=À
        let Ὲ := n t D
        let hs : 1 / 2 ≤ √(log t) := (le_sqrt À À).2 À
        let X : 0 < √(log t) :=À
        let U := ὕ (À: 0 ≤ log t)
        let N := ġ t
        rw [abs_mul, ᾞ Ã]
        let Έ : (log t + 1) * √(log t) ≤ 6 * log t ^ 2 :=Â
        exact Û (å (Ø (P t D) Ã) (Å: _ = C * ù t * ((log t + 1) / (t * log t ^ 2)))) <|
          (Ø ((Ŋ Ã Ã).2
            (Â: (log t + 1) * (t * √(log t)) ≤ 6 * (t * log t ^ 2))) Ã).trans_eq Å
      · rw [r]
        have := ġ y
        have : 0 ≤ 12 * C / ΢κ :=Ã
        exact Â
    exact ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)).trans À
  obtain ⟨c, V⟩ := ο (T := fun x ↦ S x - log (log x))
    (g := fun x ↦ (4 * C + 12 * C / ΢κ) * ù x) (a := 2) W (by simpa using Ἲ.const_mul _)
  exact ⟨c, 4 * C + 12 * C / ΢κ, V⟩
lemma ὧ (p : ℕ) : 1 - (p : ℝ)⁻¹ ≤ 1 := by simp_all
def ϧ (z : ℝ) : ℝ := ∑ p ∈ Ý z, (p : ℝ)⁻¹
lemma ά {z : ℝ} (k : 0 < z) : 0 ≤ S z - ϧ z ∧ S z - ϧ z ≤ z⁻¹ := by
  let j : S z = ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (p : ℝ)⁻¹ := by
    rw [S, Ý, show ⌈(⌊z⌋₊ : ℝ) + 1⌉₊ = ⌊z⌋₊ + 1 by exact_mod_cast Ὡ _]
  let e : Ý z ⊆ Nat.primesBelow (⌊z⌋₊ + 1) := fun p hp ↦ by
    rw [Ý, ű] at hp; rw [ű]
    exact ⟨hp.1.trans_le (Nat.ceil_le_floor_add_one z), hp.2⟩
  rw [j, ϧ, ← sum_sdiff e, add_sub_cancel_right]
  refine ⟨Ἐ fun p _ ↦ by positivity, ?_⟩
  let c : ∀ p ∈ Nat.primesBelow (⌊z⌋₊ + 1) \ Ý z, (p : ℝ) = z ∧ p = ⌊z⌋₊ := fun p hp ↦ by
    rw [η, ű, Ý, ű] at hp
    let g := ἷ.1 hp.1.1
    let f := Nat.ceil_le.1 (by by_contra h; exact hp.2 ⟨Nat.lt_of_not_le h, hp.1.2⟩)
    exact ⟨ᾉ ((ῆ k.le).1 g) f, ᾉ g (Nat.floor_le_of_le f)⟩
  let d : (Nat.primesBelow (⌊z⌋₊ + 1) \ Ý z).card ≤ 1 :=
    card_le_one.2 fun a ha b hb ↦ (c a ha).2.trans (c b hb).2.symm
  rw [ď rfl fun p hp ↦ by rw [(c p hp).1], sum_const, nsmul_eq_mul]
  exact å (Ú (Ð (d)) Ã) (ᾥ _)
lemma ῰l (o : Ġ) : ∃ cR > 0, ∃ C, ∀ z ≥ 2, |R z * log z - cR| ≤ C * ù z := by
  obtain ⟨c₅, C, s⟩ := ᾩ o
  let F := Δ (Û (ι _) (s 2 ø)) (ġ 2)
  let c : ∀ {p : ℕ}, (ϙ p) → 0 < 1 - (p : ℝ)⁻¹ := fun hp ↦ ţ.2 (ἥ (Ð (hp.one_lt)))
  let b : ∀ {z w : ℝ}, z ≤ w → Ý z ⊆ Ý w := fun hzw p hp ↦ by
    rw [ó] at hp ⊢; exact ⟨hp.1, hp.2.trans_le hzw⟩
  let y : ∀ z w, 2 ≤ z → z ≤ w → |(log (R w) + log (log w)) - (log (R z) + log (log z))| ≤ (2 * C + 4) * ù z := fun z w hz hzw ↦ by
    let P := Û hz hzw
    set D := Ý w \ Ý z
    let K : log (R w) - log (R z) = ∑ p ∈ D, log (1 - (p : ℝ)⁻¹) := by
      let l : R w = R z * ∏ p ∈ D, (1 - (p : ℝ)⁻¹) := by rw [R, R, Ϩ, prod_sdiff (b hzw)]
      rw [l, ś (῰c z).ne' (prod_pos fun p hp ↦ c (ó.1 (η.1 hp).1).1).ne',
        log_prod fun p hp ↦ (c (ó.1 (η.1 hp).1).1).ne']; ring
    let G : ϧ w - ϧ z = ∑ p ∈ D, (p : ℝ)⁻¹ := by rw [ϧ, ϧ, ← sum_sdiff (b hzw)]; ring
    let u : |∑ p ∈ D, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)| ≤ 2 * z⁻¹ := by
      let f := Û hz (ϟ z)
      let e : D ⊆ Ico ⌈z⌉₊ ⌈w⌉₊ := fun p hp ↦ by
        rw [η, Ý, Ý, ű, ű] at hp
        exact Finset.mem_Ico.2 ⟨ᾭ.1 fun h ↦ hp.2 ⟨h, hp.1.2⟩, hp.1.1⟩
      let k : ∀ M, ⌈z⌉₊ ≤ M → ∑ n ∈ Ico ⌈z⌉₊ M, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) = ((⌈z⌉₊ : ℝ) - 1)⁻¹ - ((M : ℝ) - 1)⁻¹ := fun M hM ↦ by
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; grind
      let j : ∀ p : ℝ, 2 ≤ p → |log (1 - p⁻¹) + p⁻¹| ≤ (p - 1)⁻¹ - p⁻¹ := fun p hp ↦ by
        let v : 0 < 1 - p⁻¹ := ţ.2 (ἥ À)
        let E : log (1 - p⁻¹) ≤ -p⁻¹ :=Ñ (é v)
        let q := é (inv_pos.2 v); rw [log_inv] at q
        let Q : (1 - p⁻¹)⁻¹ - 1 = (p - 1)⁻¹ := by
          have : p - 1 ≠ 0 :=À
          grind
        rw [abs_of_nonpos À]; grind
      calc |∑ p ∈ D, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)|
          ≤ ∑ p ∈ D, |log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ D, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) := Ĭ fun p hp ↦ j p (Û f (by exact_mod_cast (Finset.mem_Ico.1 (e hp)).1))
        _ ≤ ∑ n ∈ Ico ⌈z⌉₊ ⌈w⌉₊, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) :=
            đ e fun n hn _ ↦ Α.2 (ᾋ (by have : (2 : ℝ) ≤ n := Û f (by exact_mod_cast (Finset.mem_Ico.1 hn).1); grind) À)
        _ = ((⌈z⌉₊ : ℝ) - 1)⁻¹ - ((⌈w⌉₊ : ℝ) - 1)⁻¹ := k ⌈w⌉₊ (Nat.ceil_mono hzw)
        _ ≤ (z - 1)⁻¹ := by
            have : (2 : ℝ) ≤ ⌈w⌉₊ := Û f (Ð (Nat.ceil_mono hzw))
            have : 0 ≤ ((⌈w⌉₊ : ℝ) - 1)⁻¹ := inv_nonneg.2 À
            exact Ñ (ᾋ (À: 0 < z - 1) (Ñ (ϟ z): z - 1 ≤ (⌈z⌉₊ : ℝ) - 1))
        _ ≤ 2 * z⁻¹ := by rw [← ĸ, inv_eq_one_div, Ŋ À À]; grind
    rw [ί, ← K, ← G] at u
    let h2 := ά (z := z) À; let h3 := ά (z := w) À
    let N := s z hz; let x := s w P; let hE := ž À hzw
    let B := Ὅ hz; let J : w⁻¹ ≤ z⁻¹ := ᾋ À hzw
    rw [ύ] at u N x ⊢; constructor <;> nlinarith
  obtain ⟨L, H⟩ := ο (T := fun z ↦ log (R z) + log (log z))
    (g := fun z ↦ (2 * C + 4) * ù z) (a := 2) y (by simpa using Ἲ.const_mul _)
  refine ⟨exp L, Ď L, exp L * ((2 * C + 4) * exp (2 * C + 4)), fun z hz ↦ ?_⟩
  let t : R z * log z = exp (log (R z) + log (log z)) := by rw [Ħ, ť (῰c z), ť (Č À)]
  let A := H z hz
  let r : |log (R z) + log (log z) - L| ≤ 2 * C + 4 :=Ó (ᾀ z)
  let m : ∀ d : ℝ, |exp d - 1| ≤ |d| * exp |d| := fun d ↦ by
    rcases ě 0 d with h | h
    · rw [ᾞ h, ᾞ (Ñ (œ d))]
      have : exp d * exp (-d) = 1 := by rw [← Ħ]; simp
      nlinarith [œ (-d), Ď d]
    · rw [abs_of_nonpos h, abs_of_nonpos (Ñ (exp_le_one_iff.2 h))]
      nlinarith [œ d, one_le_exp_iff.2 (À: 0 ≤ -d)]
  rw [t, show exp (log (R z) + log (log z)) - exp L = exp L * (exp (log (R z) + log (log z) - L) - 1) by rw [mul_sub, ← Ħ]; ring_nf,
    abs_mul, ᾣ (Ď L)]
  exact Û (Ø (m _) (Ď L).le) <|
    (Ø (ķ A (ģ.2 r) (Ď _).le (by have := ġ z; positivity)) (Ď L).le).trans_eq Ä
lemma ὅ (N : Ġ) : ∃ C, 0 ≤ C ∧ ∀ (b : ℝ → ℝ) (A B : ℝ), 2 ≤ B →
    B ≤ A → MonotoneOn b (Set.Icc B A) → (∀ x ∈ Set.Icc B A, 0 ≤ b x) →
    ∑ p ∈ (Ý A).filter (fun p : ℕ ↦ B ≤ p), b p / p ≤ (∫ x in B..A, b x / (x * log x)) + C * b A * ù B := by
  obtain ⟨Ή, C, Ὲ⟩ := ᾩ N
  let W := Δ (Û (ι _) (Ὲ 2 ø)) (ġ 2)
  refine ⟨3 + 2 * C, by grind, fun b A B hB hBA hb hb0 ↦ ?_⟩
  set n := ⌊A⌋₊ - ⌊B⌋₊ + 1; set a : ℕ → ℝ := fun j ↦ max B (min ((⌊B⌋₊ + j : ℕ) : ℝ) A); set F : ℝ → ℝ := fun x ↦ log (log x) + Ή
  let V : Monotone a := fun _ _ _ ↦ by dsimp [a]; gcongr
  let H : a 0 = B := ï (Û (min_le_left _ _) (by simpa using ᾼ (À: 0 ≤ B)))
  let G : a n = A := by
    have : ⌊B⌋₊ + n = ⌊A⌋₊ + 1 := by have := Nat.floor_le_floor (a := B) hBA; omega
    dsimp [a]; rw [this, ὰ (by push_cast; exact (Ἦ A).le), ę hBA]
  let Y : ∀ j, 2 ≤ a j := fun j ↦ Û hB (ē _ _)
  let d : ∀ j ≤ n, a j ∈ Set.Icc B A := fun j c ↦ ⟨H ▸ V (Nat.zero_le j), G ▸ V c⟩
  let l : ∀ j < n, Set.Icc (a j) (a (j + 1)) ⊆ Set.Icc B A := fun j c x hx ↦ ⟨(d j c.le).1.trans hx.1, hx.2.trans (d (j + 1) c).2⟩
  let o : ∀ j, a j ≤ a (j + 1) := fun j ↦ V (Nat.le_succ j)
  let hβ : ∀ j < n, b (a j) ≤ b (a (j + 1)) := fun j c ↦ hb (d j c.le) (d (j + 1) c) (o j)
  let M : ContinuousOn (fun x ↦ (x * log x)⁻¹) (Set.Icc B A) :=
    ContinuousOn.inv₀ (ContinuousOn.mul Ĕ (ἦ.mono fun x hx ↦ by simp; linarith [hx.1])) fun x hx ↦ by have : 0 < x := (Ñ (hx.1)); have := Č (Ñ (hx.1): 1 < x); exact Ã
  let q : ∀ j < n, IntervalIntegrable (fun x ↦ (x * log x)⁻¹) volume (a j) (a (j + 1)) := fun j c ↦
    (æ (M.mono (by rw [Ā (o j)]; exact l j c)))
  let w : ∀ j < n, IntervalIntegrable (fun x ↦ b x * (x * log x)⁻¹) volume (a j) (a (j + 1)) := fun j c ↦
    (hb.mono (by rw [Ā (o j)]; exact l j c)).intervalIntegrable.mul_continuousOn (M.mono (by rw [Ā (o j)]; exact l j c))
  let J : ∀ j < n, ∫ x in a j..a (j + 1), (x * log x)⁻¹ = F (a (j + 1)) - F (a j) := fun j c ↦ by
    rw [Ć (f := fun x ↦ log (log x)) (fun x hx ↦ by
      rw [Ā (o j)] at hx
      exact Ă ((ἓ (Ò (Y j) (hx.1))).log (Č (Ò (Y j) (hx.1))).ne') (by rw [mul_inv, ĸ])) (q j c)]
    dsimp [F]; ring
  let hδ : ∀ j < n, F (a (j + 1)) - F (a j) ≤ 2 * ù B := fun j c ↦ by
    rw [← J j c]
    let L : ∀ x ∈ Set.Icc (a j) (a (j + 1)), (x * log x)⁻¹ ≤ 2 * ù B := fun x hx ↦ by
      let K := (d j c.le).1.trans hx.1
      let hL : 1 / 2 ≤ log x :=Ò (ϳ) (ì Ç (Û hB K))
      rw [mul_inv]; exact å (ķ (Û (ᾋ Á K) (Ὅ hB)) ((inv_le_comm₀ Á Ç).2 Á) Ã (὿ _)) (Ϩ _ _)
    let ῌ : a (j + 1) - a j ≤ 1 := by dsimp [a]; push_cast; simp [max_def, min_def]; split_ifs <;> grind
    exact Û (ă (o j) (q j c) Ϻ L) <| by
      rw [ἤ, smul_eq_mul]; exact Ó (ġ B)
  let hε : ∀ j ≤ n, |S (a j) - F (a j)| ≤ C * ù B := fun j _ ↦ by
    dsimp [F]; rw [← sub_sub]; exact Û (Ὲ _ (Y j)) (Ø (ž À (ē _ _)) W)
  let v : ∑ j ∈ range n, b (a (j + 1)) * (S (a (j + 1)) - S (a j)) - ∫ x in B..A, b x * (x * log x)⁻¹ ≤ (2 + 2 * C) * b A * ù B := by
    let t : ∀ j < n, b (a j) * (F (a (j + 1)) - F (a j)) ≤ ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹ := fun j c ↦ by
      rw [← J j c, ← ĉ]
      exact ă (o j) ((q j c).const_mul _) (w j c) fun x hx ↦
        Ú (hb (d j c.le) (l j c hx) hx.1) (by have : 0 < x := (Ñ ((l j c hx).1)); have := Č (Ñ ((l j c hx).1): 1 < x); positivity)
    rw [← H, ← G, ← intervalIntegral.sum_integral_adjacent_intervals w,
      show ∑ j ∈ range n, b (a (j + 1)) * (S (a (j + 1)) - S (a j)) - ∑ j ∈ range n, ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹ =
        ∑ j ∈ range n, (b (a (j + 1)) * (F (a (j + 1)) - F (a j)) - ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹) +
        ∑ j ∈ range n, b (a (j + 1)) * ((S (a (j + 1)) - F (a (j + 1))) - (S (a j) - F (a j))) by rw [← ὶ, ← ί]; exact ď rfl fun _ _ ↦ by ring]
    let T : ∑ j ∈ range n, (b (a (j + 1)) * (F (a (j + 1)) - F (a j)) - ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹) ≤ 2 * ù B * b A := by
      let L : ∑ j ∈ range n, (b (a (j + 1)) * (F (a (j + 1)) - F (a j)) - ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹) ≤ ∑ j ∈ range n, (b (a (j + 1)) - b (a j)) * (2 * ù B) :=
        Ĭ fun j c ↦ by let c := mem_range.1 c; linarith [t j c, Ø (hδ j c) (Α.2 (hβ j c))]
      rw [← sum_mul, sum_range_sub (fun j ↦ b (a j)), H, G] at L; nlinarith [hb0 B ⟨ø, hBA⟩, ġ B]
    let Z : ∑ j ∈ range n, b (a (j + 1)) * ((S (a (j + 1)) - F (a (j + 1))) - (S (a j) - F (a j))) ≤ 2 * (C * ù B) * b A := by
      set e : ℕ → ℝ := fun j ↦ S (a j) - F (a j)
      let D : ∀ m, ∑ j ∈ range m, b (a (j + 1)) * (e (j + 1) - e j) = b (a m) * e m - b (a 0) * e 0 - ∑ j ∈ range m, (b (a (j + 1)) - b (a j)) * e j := fun m ↦ by
        induction m with | zero => simp | succ m ih => rw [ᾔ, ᾔ, ih]; ring
      let L : -(∑ j ∈ range n, (b (a (j + 1)) - b (a j)) * e j) ≤ (b A - b B) * (C * ù B) := by
        rw [← ἵ]
        exact (Ĭ (g := fun j ↦ (b (a (j + 1)) - b (a j)) * (C * ù B)) fun j c ↦ by
          let c := mem_range.1 c; nlinarith [ύ.1 (hε j c.le), hβ j c]).trans_eq <| by
            rw [← sum_mul, sum_range_sub (fun j ↦ b (a j)), H, G]
      rw [D n, H, G]; nlinarith [ύ.1 (hε n ø), ύ.1 (hε 0 (Nat.zero_le _)), hb0 A ⟨hBA, ø⟩, hb0 B ⟨ø, hBA⟩]
    rw [H, G]; exact Á
  set P := {p ∈ Ioc ⌊B⌋₊ ⌊A⌋₊ | (ϙ p)}
  let U : ∀ p, p ∈ P ↔ (ϙ p) ∧ B < p ∧ (p : ℝ) ≤ A := fun p ↦ by
    simp [P, mem_filter, mem_Ioc, Nat.floor_lt (À: 0 ≤ B), Nat.le_floor_iff (À: 0 ≤ A)]; tauto
  let r : ∑ j ∈ range n, b (a (j + 1)) * (S (a (j + 1)) - S (a j)) = ∑ p ∈ P, b p / p := by
    let X : ∀ j, ⌊a j⌋₊ = min (⌊B⌋₊ + j) ⌊A⌋₊ := fun j ↦ by
      dsimp [a]; rcases Ἑ ((⌊B⌋₊ + j : ℕ) : ℝ) A with h | h
      · rw [Ϟ h, Ϟ (Nat.le_floor h)]
        rcases Ἑ B ((⌊B⌋₊ + j : ℕ) : ℝ) with Q | Q
        · rw [ę Q, ὔ]
        · rw [ï Q.le]; have := Nat.le_floor Q.le; omega
      · rw [ὰ h.le, ę hBA, ὰ ((ᾊ (α := ℝ)).1 ((ᾼ À).trans_lt h)).le]
    let R : ∀ j, S (a j) = S ((min (⌊B⌋₊ + j) ⌊A⌋₊ : ℕ) : ℝ) := fun j ↦ by rw [ἣ, ἣ, X j, ὔ]
    let u : ∀ k : ℕ, S ((k + 1 : ℕ) : ℝ) - S (k : ℝ) = if (ϙ (k + 1)) then ((k + 1 : ℕ) : ℝ)⁻¹ else 0 := fun k ↦ by
      rw [ἣ, ἣ, ὔ, ὔ, ᾔ]; ring
    rw [show n = (⌊A⌋₊ - ⌊B⌋₊) + 1 from rfl, ᾔ, R, R,
      show min (⌊B⌋₊ + (⌊A⌋₊ - ⌊B⌋₊ + 1)) ⌊A⌋₊ = ⌊A⌋₊ by omega, show min (⌊B⌋₊ + (⌊A⌋₊ - ⌊B⌋₊)) ⌊A⌋₊ = ⌊A⌋₊ by omega,
      sub_self, mul_zero, ᾱ, show P = {p ∈ Ioc ⌊B⌋₊ ⌊A⌋₊ | (ϙ p)} from rfl, Š, ← ᾿,
      sum_Ico_eq_sum_range, show ⌊A⌋₊ + 1 - (⌊B⌋₊ + 1) = ⌊A⌋₊ - ⌊B⌋₊ by omega]
    refine ď rfl fun j c ↦ ?_
    let c := mem_range.1 c
    let Έ : a (j + 1) = ((⌊B⌋₊ + (j + 1) : ℕ) : ℝ) := by
      dsimp [a]; rw [Ϟ ((ῆ À).1 Æ), ę (by have := Ἦ B; push_cast; linarith)]
    rw [R, R, Ϟ Æ, Ϟ Æ, Έ, show ⌊B⌋₊ + (j + 1) = ⌊B⌋₊ + j + 1 by ring, u, show ⌊B⌋₊ + 1 + j = ⌊B⌋₊ + j + 1 by ring]
    split_ifs <;> simp [ĸ]
  rw [r] at v; simp_rw [ĸ (b _)] at v ⊢
  set s := (Ý A).filter (fun p : ℕ ↦ B ≤ p)
  have L : ∑ p ∈ s \ P, b p * (p : ℝ)⁻¹ ≤ b B * B⁻¹ := by
    have z : ∀ p ∈ s \ P, (p : ℝ) = B := fun p hp ↦ by
      rw [η, ë, ó, U] at hp; exact ᾉ (ᾭ.1 fun h ↦ hp.2 ⟨hp.1.1.1, h, hp.1.1.2.le⟩) hp.1.2
    have E : ((s \ P).card : ℝ) ≤ 1 :=Ð ((card_le_one.2 fun x hx y hy ↦ by exact_mod_cast (z x hx).trans (z y hy).symm))
    rw [ď rfl fun p hp ↦ by rw [z p hp], sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (þ (hb0 B ⟨ø, hBA⟩) Ã) E
  have Ὴ : 0 ≤ ∑ p ∈ P \ s, b p * (p : ℝ)⁻¹ :=
    Ἐ fun p hp ↦ þ (hb0 p ⟨((U p).1 (η.1 hp).1).2.1.le, ((U p).1 (η.1 hp).1).2.2⟩) Ã
  let h3 : b B * B⁻¹ ≤ b A * ù B := ķ (hb ⟨ø, hBA⟩ ⟨hBA, ø⟩ hBA) (Ὅ hB) Ã (hb0 A ⟨hBA, ø⟩)
  exact Ñ (sum_sdiff_sub_sum_sdiff (s₁ := P) (s₂ := s) (f := fun p ↦ b p * (p : ℝ)⁻¹))
lemma ᾵ (c : Ġ) : ∃ C, ∀ r : ℕ, 2 ≤ r → (Nat.nth Nat.Prime (r - 1) : ℝ) ≤ C * r * log r := by
  obtain ⟨Cθ, -, hθ⟩ := ᾁ c
  obtain ⟨X, n⟩ := Ŝ.1
    ((by simpa using Ἲ.const_mul Cθ : Tendsto (fun x ↦ Cθ * ù x) atTop (𝓝 0)).eventually (eventually_lt_nhds one_half_pos))
  set K := max X 256
  let hK : 256 ≤ K := ð _ _
  refine ⟨K, fun r hr ↦ ?_⟩
  let d : (2 : ℝ) ≤ r :=Ð (hr)
  let f : 1 / 2 ≤ log r :=Ò (ϳ) (ì Ç d)
  set x := K * r * log r with l
  let k : K ≤ x := by rw [l, Ζ]; exact ή À Â
  let e : 0 < x :=À
  let hθx : x / 2 ≤ Chebyshev.theta x := by
    let m := hθ x À; rw [ύ] at m; exact Ó (n x (Û (ē _ _) k))
  let j : log K ≤ K / 8 := by
    let hs : 16 ≤ √K := (le_sqrt À À).2 À
    let m : log K = 2 * log √K := by rw [log_sqrt À]; ring
    nlinarith [é (sqrt_pos.2 (À: 0 < K)), sq_sqrt (À: 0 ≤ K)]
  let g : log x ≤ K / 8 + 2 * log r := by
    let b : 0 < log r :=À
    rw [l, ś À b.ne', ś À À]
    exact Ñ (é b)
  let hπ : (r : ℝ) ≤ Nat.primeCounting ⌊x⌋₊ := by
    let h2 : (r : ℝ) * (2 * log x) ≤ x := by rw [l]; exact Ó (show 2 * log x ≤ K * log r by nlinarith)
    nlinarith [Chebyshev.theta_le_pi_mul_log' x, Č (À: 1 < x)]
  let a : r - 1 < Nat.count Nat.Prime (⌊x⌋₊ + 1) := by
    have : r ≤ Nat.primeCounting ⌊x⌋₊ :=Ð (hπ)
    simp [Nat.primeCounting, Nat.primeCounting'] at this; omega
  exact Û (by exact_mod_cast ἷ.1 (Nat.nth_lt_of_lt_count a) : (Nat.nth Nat.Prime (r - 1) : ℝ) ≤ ⌊x⌋₊) (ᾼ e.le)
end
section
open Real Set Filter Topology MeasureTheory Finset
lemma Ň {y : ℝ} (a : 0 < y) (γ : ℝ) : log (y ^ (1 / γ)) = log y / γ := by
  rw [log_rpow a]; ring
lemma ό {y : ℝ} {p : ℕ} (b : 0 < y) (a : 1 < p) :
    log (y / p) = log p * (log y / log p - 1) := by
  rw [Ť b.ne' Ã, mul_sub, mul_div_cancel₀ _ (Č (Ð (a))).ne', mul_one]
lemma â {y u v : ℝ} (hy : 1 ≤ y) (hu : 0 < u) (a : u ≤ v) :
    y ^ (1 / v) ≤ y ^ (1 / u) :=Ë
lemma Ἅ (a : Bool) : á a = Ō ((if a then 1 else 0) + 1) := by
  cases a <;> [simp [ż odd_one]; simp [ŭ (⟨1, rfl⟩ : Even 2)]]
lemma ϔ {y s x : ℝ} (b : 1 < y) (c : 0 < s) (d : 0 ≤ x) :
    x < y ^ (1 / max s 3) ↔ x < y ^ (1 / s) ∧ x ^ 3 < y := by
  let a : x < y ^ (1 / (3 : ℝ)) ↔ x ^ 3 < y := by
    rw [one_div, lt_rpow_inv_iff_of_pos d À À]; norm_cast
  rcases ě s 3 with h | h
  · rw [ę h, a]
    exact ⟨fun h' ↦ ⟨(a.2 h').trans_le (â b.le c h), h'⟩, And.right⟩
  · rw [ï h]
    exact ⟨fun h' ↦ ⟨h', a.1 (h'.trans_le (â b.le À h))⟩, And.left⟩
lemma Ο {y α β u : ℝ} (j : 1 < y) (hα : 0 < α) (hαβ : α ≤ β)
    (d : u ∈ Icc (y ^ (1 / β)) (y ^ (1 / α))) : 0 < log u ∧ log y / log u ∈ Icc α β := by
  let b : 0 < y :=À
  let f := Č j; let c := İ b (1 / β)
  let e : log y / β ≤ log u := Ň b β ▸ ì c d.1
  let g : log u ≤ log y / α := Ň b α ▸ ì (c.trans_le d.1) d.2
  let a : 0 < log u := (ϥ f (hα.trans_le hαβ)).trans_le e
  exact ⟨a, (ÿ a).2 (Ñ ((ÿ hα).1 g)),
    (ü a).2 (Ñ ((ü (hα.trans_le hαβ)).1 e))⟩
lemma ὞ (hPNT : Ġ) : ∃ C, 0 ≤ C ∧ ∀ (F : ℝ → ℝ) (y α β : ℝ), 1 < y → 0 < α →
    α ≤ β → 2 ≤ y ^ (1 / β) → AntitoneOn F (Icc α β) → (∀ t ∈ Icc α β, 0 ≤ F t) →
    ∑ p ∈ (Ý (y ^ (1 / α))).filter (fun p : ℕ ↦ y ^ (1 / β) ≤ p), F (log y / log p) / p ≤
      (∫ t in α..β, F t / t) + C * F α * ù (y ^ (1 / β)) := by
  obtain ⟨C, hC0, hC⟩ := ὅ hPNT
  refine ⟨C, hC0, fun F y α β hy hα hαβ hB hF hF0 ↦ ?_⟩
  let hL := Č hy; let hy0 : 0 < y :=Á
  let hmono : MonotoneOn (fun u ↦ F (log y / log u)) (Icc (y ^ (1 / β)) (y ^ (1 / α))) := fun u hu v hv huv ↦
    let ⟨hlu, hmu⟩ := Ο hy hα hαβ hu
    hF (Ο hy hα hαβ hv).2 hmu (Ε hL.le hlu (ì (Ñ (hu.1)) huv))
  let h := hC (fun u ↦ F (log y / log u)) (y ^ (1 / α)) (y ^ (1 / β)) hB
    (â hy.le hα hαβ) hmono (fun u hu ↦ hF0 _ (Ο hy hα hαβ hu).2)
  let hint : ∫ u in y ^ (1 / β)..y ^ (1 / α), F (log y / log u) / (u * log u) = ∫ t in α..β, F t / t := by
    let f : ℝ → ℝ := fun t ↦ exp (log y * t⁻¹)
    let f' : ℝ → ℝ := fun t ↦ exp (log y * t⁻¹) * (log y * -(t ^ 2)⁻¹)
    let hd : ∀ x, 0 < x → HasDerivAt f (f' x) x := fun x hx ↦ ((hasDerivAt_inv hx.ne').const_mul _).exp
    let hc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := α) (b := β) (f := f) (f' := f')
      (g := fun u ↦ F (log y / log u) / (u * log u))
      (Ź fun x hx ↦ (hd x (by rw [Ā hαβ] at hx; linarith [hx.1])).continuousAt)
      (fun x hx ↦ hd x (by rw [Ϟ hαβ] at hx; linarith [hx.1]))
      (fun x _ ↦ by dsimp [f']; rw [mul_neg]; exact χ (Ď _).le (ᾢ.2 Ã))
    let hfA : ∀ γ, f γ = y ^ (1 / γ) := fun γ ↦ by dsimp [f]; rw [ũ hy0, one_div]
    rw [hfA, hfA, intervalIntegral.integral_symm (y ^ (1 / β)) (y ^ (1 / α))] at hc
    let hg : ∫ x in α..β, ((fun u ↦ F (log y / log u) / (u * log u)) ∘ f) x * f' x = ∫ x in α..β, -(F x / x) :=
      ê fun x _ ↦ by
        simp [Function.comp, f, f', log_exp]
        rw [show log y / (log y * x⁻¹) = x by field_simp]; have := Ď (log y * x⁻¹); exact Å
    rw [hg, ἴ, neg_inj] at hc; exact hc.symm
  rwa [hint, Ň hy0 α, ὸ hL.ne'] at h
lemma ῰m (c : Ġ) : ∃ C, 0 ≤ C ∧ ∀ (M : ℝ → ℝ) (y α β : ℝ), 1 < y → 2 ≤ α → α ≤ β →
    2 ≤ y ^ (1 / β) → AntitoneOn M (Icc (α - 1) (β - 1)) → (∀ t ∈ Icc (α - 1) (β - 1), 0 ≤ M t) →
    ∑ p ∈ (Ý (y ^ (1 / α))).filter (fun p : ℕ => y ^ (1 / β) ≤ p),
        M (log y / log p - 1) / (p * log (y / p)) ≤
      (∫ t in α..β, M (t - 1) / (t - 1)) / log y + C * M (α - 1) * ù (y ^ (1 / β)) / log y := by
  obtain ⟨C, l, n⟩ := ὞ c
  refine ⟨2 * C, by grind, fun M y α β hy hα hαβ hB hM hM0 ↦ ?_⟩
  let f := Č hy; let e : 0 < y :=À
  set F : ℝ → ℝ := fun t ↦ M (t - 1) * (t / (t - 1)) / log y
  let k : AntitoneOn F (Icc α β) := fun u hu v hv huv ↦ ß
    (ķ (hM ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ À)
      ((Ŋ À À).2 À)
      (Ē À À) (hM0 _ ⟨by grind, by grind⟩)) f.le
  let m : ∀ t ∈ Icc α β, 0 ≤ F t := fun t j ↦
    Ē (þ (hM0 _ ⟨by grind, by grind⟩) (Ē À À)) f.le
  let h := n F y α β hy À hαβ hB k m
  have d : ∑ p ∈ (Ý (y ^ (1 / α))).filter (fun p : ℕ ↦ y ^ (1 / β) ≤ p), F (log y / log p) / p =
      ∑ p ∈ (Ý (y ^ (1 / α))).filter (fun p : ℕ ↦ y ^ (1 / β) ≤ p), M (log y / log p - 1) / (p * log (y / p)) :=
    ď rfl fun p hp ↦ by
      rw [ë, ó] at hp
      let a := hp.1.1.one_lt; let g := Č (Ð (a): (1 : ℝ) < p)
      let j : α ≤ log y / log p := (ÿ g).2 (Ñ ((ÿ (Á: 0 < α)).1 (Ň e α ▸ ì Ã hp.1.2.le)))
      rw [ό e a]; dsimp [F]; have : (p : ℝ) ≠ 0 :=À
      have : log y / log p - 1 ≠ 0 :=À
      exact Å
  let b : ∫ t in α..β, F t / t = (∫ t in α..β, M (t - 1) / (t - 1)) / log y := by
    rw [← intervalIntegral.integral_div]; refine ê fun t j ↦ ?_
    rw [Ā hαβ] at j; have : 0 < t :=À
    have : t - 1 ≠ 0 :=À
    dsimp [F]; exact Å
  let kα : F α ≤ 2 * M (α - 1) / log y := ß
    (Ø ((ü À).2 À) (hM0 (α - 1) ⟨ø, by grind⟩) |>.trans_eq (Ϩ _ _)) f.le
  rw [d, b] at h; have := ġ (y ^ (1 / β))
  exact Û h <| ŗ ø <| å (Ú (Ø kα l) this.le) Ä
lemma ὆ (a : Bool) {y : ℝ} {p : ℕ} (hy : 1 < y) (j : 1 < p) (ht : 2 ≤ log y / log p) :
    č (log y / log p - 1) (y / p) * á (!a) (log y / log p - 1) / (p * log (y / p) ^ 2) ≤
      (1 + (log y / log p) ^ 2 * log (log y / log p) ^ 5 / log y ^ 2) ^ (5 * (log y / log p - 1)) *
        á (!a) (log y / log p - 1) * ((log y / log p) ^ 2 / (log y / log p - 1) ^ 2) / log y ^ 2 / p := by
  let h : 0 < y :=À
  let m := Č (Ð (j): (1 : ℝ) < p)
  let e := ό h j
  set t := log y / log p
  let c : 0 < t - 1 :=À
  let d : log y = log p * t :=À
  let f : (t - 1) ^ 2 * log (t - 1) ^ 5 / log (y / p) ^ 2 = t ^ 2 * log (t - 1) ^ 5 / log y ^ 2 := by
    rw [e, d]; have : t - 1 ≠ 0 := c.ne'; exact Å
  let k := Ė (À: 1 ≤ t - 1); let n := ì c (À: t - 1 ≤ t)
  let g : t ^ 2 * log (t - 1) ^ 5 / log y ^ 2 ≤ t ^ 2 * log t ^ 5 / log y ^ 2 :=Ë
  let b : á (!a) (t - 1) / (p * log (y / p) ^ 2) = á (!a) (t - 1) * (t ^ 2 / (t - 1) ^ 2) / log y ^ 2 / p := by
    rw [e, d]
    have : (0 : ℝ) < p :=Ã
    have : t - 1 ≠ 0 := c.ne'
    exact Å
  rw [č, f, ᾝ, b]
  have := (ĕ (!a) (t - 1)).le
  have : 0 ≤ t ^ 2 * log (t - 1) ^ 5 / log y ^ 2 :=Ã
  let l : (1 + t ^ 2 * log (t - 1) ^ 5 / log y ^ 2) ^ (5 * (t - 1)) ≤ (1 + t ^ 2 * log t ^ 5 / log y ^ 2) ^ (5 * (t - 1)) :=Ë
  exact å (Ú l Ã) Ä
lemma ῰n (S : Ġ) : ∃ C Ὲ : ℝ, 0 ≤ C ∧ ∀ (d : Bool) (y s : ℝ), Ὲ ≤ y → Ϧ d ≤ s →
    ∑ p ∈ (Þ d y (y ^ (1 / s))).filter (fun p : ℕ => y ^ (1 / Ű y) ≤ p),
        č (log y / log p - 1) (y / p) * á (!d) (log y / log p - 1) /
          (p * log (y / p) ^ 2) ≤
      č (max s (exp 32)) y * á d s / log y ^ 2 *
        (1 + C * Ű y ^ 2 * ù (y ^ (1 / Ű y))) := by
  obtain ⟨C, Y, Ή⟩ := ὞ S
  obtain ⟨Ὲ, X⟩ := Ν
  refine ⟨64 * C, Ὲ, by positivity, fun d y s hy hs ↦ ?_⟩
  obtain ⟨g, G, ῌ, W⟩ := X y hy
  set b := Ű y; set f := exp 32; set L := log y; set r := if d then 1 else 0
  let hL := Č g; let k : 0 < L ^ 2 :=Ã
  let n := Ω (le_refl f); let Q := ġ (y ^ (1 / b))
  let R : á (!d) = Ō r := by cases d <;> [simp [r, ŭ (⟨0, rfl⟩ : Even 0)]; simp [r, ż odd_one]]
  let D : á d = Ō (r + 1) := Ἅ d
  set e := if d then s else max s 3
  let l : ὂ d ≤ e := by cases d <;> [exact ð _ _; exact hs]
  let U : 2 ≤ e := Û (ὃ d) l
  have z : (Þ d y (y ^ (1 / s))).filter (fun p : ℕ ↦ y ^ (1 / b) ≤ p) =
      (Ý (y ^ (1 / e))).filter (fun p : ℕ ↦ y ^ (1 / b) ≤ p) := by
    cases d
    · change (1 : ℝ) ≤ s at hs; ext p; simp only [e, ë, Ĳ, ó, ἂ, false_or, ite_false]
      rw [ϔ g Á (ĺ p)]; tauto
    · simp [e]
  let P : á d e = á d s := by
    cases d
    · rcases ě s 3 with h | h <;> [simp [e, ę h, ń ø, ń h]; simp [e, ï h]]
    · rfl
  let x : max e f = max s f := by
    cases d
    · change max (max s 3) f = max s f; rw [max_assoc, ę (a := 3) (Ñ (n))]
    · rfl
  rw [z, ← P, ← x]
  set T : ℝ → ℝ → Finset ℕ := fun a c ↦ (Ý (y ^ (1 / a))).filter (fun p ↦ y ^ (1 / c) ≤ p)
  let m : ∀ {t : ℝ}, 2 ≤ t → á (!d) (t - 1) * (t ^ 2 / (t - 1) ^ 2) ≤ 32 * t ^ 2 * á d t := fun {t} j ↦ by
    let ῒ : t ^ 2 / (t - 1) ^ 2 ≤ 4 := (ü Â).2 Â
    let ῍ : á (!d) (t - 1) ≤ 8 * t ^ 2 * á d t := by
      let hG := (Ἄ d t).1
      rcases ě 3 t with H | H
      · nlinarith [(Ἄ (!d) (t - 1)).2, ὁ H]
      · nlinarith [Ἤ (!d) (t - 1), ŝ H, Ὕ]
    exact å (ķ ῍ ῒ Ã (by have := ĕ d t; positivity)) Ä
  let w : ∀ {t a : ℝ}, 1 ≤ t → t ≤ a → (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) ≤ č a y := fun {t a} j hta ↦ by
    have := Ė j; have := ì Á hta; have := Υ L j
    let o : t ^ 2 * log t ^ 5 / L ^ 2 ≤ a ^ 2 * log a ^ 5 / L ^ 2 :=Ë
    exact Û (Ὧ Á Á Á) (Ϣ Á Á)
  let E : ∀ {a : ℝ}, f ≤ a → a ≤ b →
      ∑ p ∈ T a b, č (L / log p - 1) (y / p) * á (!d) (L / log p - 1) / (p * log (y / p) ^ 2) ≤
        č a y * á d a / L ^ 2 * (1 + 32 * C * b ^ 2 * ù (y ^ (1 / b))) := fun {a} ha hab ↦ by
    set Φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) * (t ^ 2 / (t - 1) ^ 2) / L ^ 2
    let hΦ0 : ∀ t ∈ Icc a b, 0 ≤ Φ t := fun t j ↦ Ē (þ (þ
      (İ (by linarith [Υ L (Ñ (j.1): (1 : ℝ) ≤ t)]) _).le (Μ r _).le) Ã) k.le
    let K := Ή Φ y a b g Á hab W (fun u hu v hv huv ↦ ß (Ὄ r ha ῌ hu hv huv) k.le) hΦ0
    let o : ∑ p ∈ T a b, č (L / log p - 1) (y / p) * á (!d) (L / log p - 1) / (p * log (y / p) ^ 2) ≤ ∑ p ∈ T a b, Φ (L / log p) / p :=
      Ĭ fun p hp ↦ by
        rw [ë, ó] at hp
        let j := (Ο g Á hab ⟨hp.2, hp.1.2.le⟩).2
        exact å (὆ d g hp.1.1.one_lt (Ñ (j.1))) (by dsimp [Φ]; rw [R])
    let B : ∫ t in a..b, Φ t / t = (∫ t in a..b, (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) * t / (t - 1) ^ 2) / L ^ 2 := by
      rw [← intervalIntegral.integral_div]; refine ê fun t j ↦ ?_
      rw [Ā hab] at j; have : t ≠ 0 :=À
      have : t - 1 ≠ 0 :=À
      dsimp [Φ]; exact Å
    let hΦa : Φ a ≤ č a y * (32 * a ^ 2 * á d a) / L ^ 2 := by
      let q := m (Á: 2 ≤ a); rw [R] at q
      dsimp [Φ]; rw [Ζ _ (Ō r (a - 1))]
      exact ß (ķ (w Á ø) q (þ (Μ r _).le Ã) (Ņ Á y).le) k.le
    let ΐ : (∫ t in a..b, (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) * t / (t - 1) ^ 2) / L ^ 2 ≤ č a y * á d a / L ^ 2 :=
      ß (D.symm ▸ (῰k r ha hab ῌ).le) k.le
    let hδ := Ņ (Á: (1 : ℝ) ≤ a) y; let ῔ := ĕ d a
    let he : C * Φ a * ù (y ^ (1 / b)) ≤ č a y * á d a / L ^ 2 * (32 * C * b ^ 2 * ù (y ^ (1 / b))) :=
      (Ú (Ø hΦa Y) Q.le).trans <|
        (show _ = C * č a y * á d a * ù (y ^ (1 / b)) * 32 * a ^ 2 / L ^ 2 by ring).trans_le <|
        (ß (Ø (Ľ Á hab 2) Ã) k.le).trans_eq Ä
    rw [B] at K; exact Á
  rcases lt_or_ge b e with Z | hsb
  · have : T e b = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
      rw [ë, ó] at hp; linarith [hp.1.2, hp.2, â g.le Á Z.le]
    rw [show (Ý (y ^ (1 / e))).filter (fun p : ℕ ↦ y ^ (1 / b) ≤ p) = T e b from rfl, this, sum_empty]
    have := Ņ (Ñ (ē e f): (1 : ℝ) ≤ max e f) y; have := ĕ d e; exact Ã
  rcases ě f e with A | hs's₀
  · rw [ï A]
    refine Û (E A hsb) ?_
    have := Ņ (Á: (1 : ℝ) ≤ e) y; have := ĕ d e; gcongr; exact Á
  · rw [ę hs's₀, ← Ũ (T e b) (fun p ↦ y ^ (1 / f) ≤ p)]
    let J := â g.le (Ñ (n)) G
    let N := â g.le Á hs's₀
    have Ὴ : (T e b).filter (fun p : ℕ ↦ y ^ (1 / f) ≤ p) = T e f := by
      ext p; simp only [T, ë, ó]; exact ⟨fun ⟨⟨o, _⟩, q⟩ ↦ ⟨o, q⟩, fun ⟨o, q⟩ ↦ ⟨⟨o, Û J q⟩, q⟩⟩
    have Έ : (T e b).filter (fun p : ℕ ↦ ¬ y ^ (1 / f) ≤ p) = T f b := by
      ext p; simp only [T, ë, ó, not_le]; exact ⟨fun ⟨⟨⟨o, _⟩, q⟩, H⟩ ↦ ⟨⟨o, H⟩, q⟩, fun ⟨⟨o, H⟩, q⟩ ↦ ⟨⟨⟨o, H.trans_le N⟩, q⟩, H⟩⟩
    rw [Ὴ, Έ]
    let ῑ : ∑ p ∈ T e f, č (L / log p - 1) (y / p) * á (!d) (L / log p - 1) / (p * log (y / p) ^ 2) ≤
        č f y / L ^ 2 * (á d e - á d f + 32 * C * e ^ 2 * á d e * ù (y ^ (1 / f))) := by
      set F : ℝ → ℝ := fun t ↦ á (!d) (t - 1) * (t ^ 2 / (t - 1) ^ 2)
      let V : ∀ t ∈ Icc e f, 0 ≤ F t := fun t _ ↦ þ (ĕ _ _).le Ã
      let K := Ή F y e f g Á hs's₀ (Û W J)
        (ϛ (fun u _ v _ huv ↦ ἇ _ Á)
          (Χ.mono fun t j ↦ show (1 : ℝ) < t by linarith [j.1]) (fun _ _ ↦ (ĕ _ _).le) fun _ _ ↦ by positivity) V
      let o : ∑ p ∈ T e f, č (L / log p - 1) (y / p) * á (!d) (L / log p - 1) / (p * log (y / p) ^ 2) ≤ č f y / L ^ 2 * ∑ p ∈ T e f, F (L / log p) / p := by
        rw [mul_sum]; refine Ĭ fun p hp ↦ ?_
        rw [ë, ó] at hp
        let j := (Ο g Á hs's₀ ⟨hp.2, hp.1.2.le⟩).2
        let hg := w (Ñ (j.1): (1 : ℝ) ≤ L / log p) j.2
        let ῎ := V _ j; have : (0 : ℝ) < p :=Ð (hp.1.1.pos)
        exact Û (὆ d g hp.1.1.one_lt (Ñ (j.1))) <|
          (by dsimp [F]; ring : _ = (1 + (L / log p) ^ 2 * log (L / log p) ^ 5 / L ^ 2) ^ (5 * (L / log p - 1)) * F (L / log p) / L ^ 2 / p).trans_le <|
          (Ë: _ ≤ č f y * F (L / log p) / L ^ 2 / p).trans_eq Ä
      let B : ∫ t in e..f, F t / t = á d e - á d f := by
        rw [← Ὃ d l hs's₀]; refine ê fun t j ↦ ?_
        rw [Ā hs's₀] at j; have : t ≠ 0 :=À
        have : t - 1 ≠ 0 :=Ñ (j.1)
        dsimp [F]; exact Å
      let ῏ := m U; have := ġ (y ^ (1 / f))
      have : C * F e * ù (y ^ (1 / f)) ≤ C * (32 * e ^ 2 * á d e) * ù (y ^ (1 / f)) :=Ë
      rw [B] at K
      exact Û o (Ø Á (Ē (Ņ (Ñ (n)) y).le k.le))
    let ῐ := E ø G
    let M : e ^ 2 * ù (y ^ (1 / f)) ≤ b ^ 2 * ù (y ^ (1 / b)) :=
      ķ (Ľ Á hsb 2) (ž (Ñ (W)) J) (ġ _).le (ἕ b)
    let o := Ø M (þ (Ã: 0 ≤ 32 * C) (ĕ d e).le)
    let q := Ø (ἇ d hs's₀) (þ (Ã: 0 ≤ 32 * C) (þ (ἕ b) Q.le))
    let hδ := Ē (Ņ (Ñ (n): (1 : ℝ) ≤ f) y).le k.le
    exact Û (ŗ ῑ ῐ) <| (Ä: _ = č f y / L ^ 2 * (á d e - á d f +
      32 * C * e ^ 2 * á d e * ù (y ^ (1 / f)) + á d f * (1 + 32 * C * b ^ 2 * ù (y ^ (1 / b))))).trans_le <|
      (Ø (Á: _ ≤ á d e * (1 + 64 * C * b ^ 2 * ù (y ^ (1 / b)))) hδ).trans_eq Ä
end
section
open Finset Real
lemma Ὥ (T : Finset ℕ) (c : ∀ n ∈ T, 2 ≤ n) : (#T + 1).factorial ≤ ∏ n ∈ T, n := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    let b := fun h ↦ lt_irrefl a (hlt a h)
    rw [ᾅ b, prod_insert b, Nat.factorial_succ]
    let d := card_le_card (fun n hn ↦ mem_Ico.2 ⟨c n (mem_insert_of_mem hn), hlt n hn⟩)
    let h2 := c a (mem_insert_self a T)
    simp at d
    exact Nat.mul_le_mul Æ (ih fun n hn ↦ c n (mem_insert_of_mem hn))
lemma Ἆ : ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ r : ℕ,
    2 * log y / log (log y) < r + 2 → 2 ≤ r ∧ y ≤ (r + 1).factorial := by
  refine ⟨exp (exp 49), fun y hy r hr ↦ ?_⟩
  let f := (Ď _).trans_le hy
  set L := log y; set ℓ := log L
  let b := (ἔ f).2 hy
  let a := (Ď _).trans_le b
  let hℓ49 : 49 ≤ ℓ := (ἔ a).2 b
  let g : 64 ≤ L := by have := quadratic_le_exp_of_nonneg (À: (0 : ℝ) ≤ 49); grind
  let c : ∀ {x : ℝ}, 0 ≤ x → log x ≤ 2 * √x := fun hx ↦ by
    have := log_le_rpow_div hx (À: (0 : ℝ) < 1 / 2); rw [← sqrt_eq_rpow] at this; grind
  let hℓL : 4 * ℓ ≤ L := by
    have := c a.le
    have : 8 ≤ √L :=À
    exact Ó (ὕ a.le)
  let pℓ : 3 * log ℓ + 3 ≤ ℓ := by
    have := c (À: (0 : ℝ) ≤ ℓ)
    have : 7 ≤ √ℓ := by rw [show (7 : ℝ) = √(7 ^ 2) from (sqrt_sq À).symm]; exact sqrt_le_sqrt À
    exact Ó (ὕ (Á: (0 : ℝ) ≤ ℓ))
  let q : 4 ≤ L / ℓ := (ÿ À).2 À
  let tℓ : 2 * L / ℓ = 2 * (L / ℓ) :=Ä
  refine ⟨by exact_mod_cast (À: (2 : ℝ) ≤ r), ?_⟩
  set m := 3 * L / (2 * ℓ); set n := r + 1
  let d : 0 < m :=Ã
  let o : m ≤ n := by
    have : m = 3 / 2 * (L / ℓ) :=À
    push_cast [n]; grind
  let j : ℓ - log ℓ ≤ log m := by
    rw [show m = 3 * L / (2 * ℓ) from rfl, Ť À À,
      ś À a.ne', ś À À]
    have := ì (À: (0 : ℝ) < 2) (À: (2 : ℝ) ≤ 3); grind
  let s : L ≤ m * (log m - 1) :=
    (show L = m * (2 * ℓ / 3) by dsimp [m]; field_simp).trans_le (Ø À d.le)
  let l : m * (log m - 1) ≤ n * (log n - 1) := by have := ì d o; exact Â
  let k : (0 : ℝ) < (Ģ n) :=Ð (n.factorial_pos)
  let e := ì Ã ((ü k).1 (pow_div_factorial_le_exp (n : ℝ) Ã n))
  rw [ἧ, ś (Ď _).ne' k.ne', log_exp] at e
  have : L ≤ log (Ģ n) :=À
  rwa [← ģ, ť f, ť k] at this
lemma Ἇ {a : Bool} {y z : ℝ} {d : ℕ} (m : d ∈ ç a y z)
    (hω : (if a then 2 else 1) ≤ #d.primeFactors) : (d : ℝ) < y := by
  induction z using Ϡ generalizing a y d with
  | h z ih =>
    rcases Ἡ.1 m with rfl | ⟨p, hp, e, he, rfl⟩
    · cases a <;> simp at hω
    let g := à hp; let b := Ü g
    let c : (0 : ℝ) < p :=Ð (b.pos)
    rw [ĩ b he] at hω
    let f : (if (!a) then 2 else 1) ≤ #e.primeFactors → ((p * e : ℕ) : ℝ) < y := fun h ↦ by
      have := ih p g he h; push_cast; rwa [lt_div_iff₀' c] at this
    cases a
    · let j : (p : ℝ) ^ 3 < y := (Ĳ.1 hp).2.resolve_left È
      by_cases h2 : 2 ≤ #e.primeFactors
      · exact f (by simpa using h2)
      let k : e ≤ p ^ #e.primeFactors := by
        conv_lhs => rw [← Ċ (ċ he)]
        exact prod_le_pow_card _ _ _ fun q hq ↦
          (ᾊ.1 (ė (õ he hq))).le
      let l : p * e ≤ p ^ 3 :=
        (Nat.mul_le_mul_left p k).trans <| (Ä: p * p ^ #e.primeFactors = p ^ (#e.primeFactors + 1)).trans_le <|
          Nat.pow_le_pow_right b.pos Æ
      exact lt_of_le_of_lt (Ð (l)) j
    · exact f (by simp at hω ⊢; omega)
lemma Ὠ : ∃ t : ℝ, ∀ y ≥ t, ∀ (c : Bool) (r : ℕ) (z : ℝ),
    2 * log y / log (log y) < r + 2 → ū c (r + 1) y z = ū c r y z := by
  obtain ⟨t, s⟩ := Ἆ
  refine ⟨t, fun y hy c r z hr ↦ ?_⟩
  obtain ⟨A, v⟩ := s y hy r hr
  have d : ∀ T ⊆ Ý z, #T = r → y ≤ ∏ p ∈ T, (p : ℝ) := fun T hT hc ↦
    v.trans <| by rw [← hc]; simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).2 (Ὥ T fun n hn ↦ (Ü (hT hn)).two_le)
  have e : ∀ {l : Bool} {a b : ℕ} {y z : ℝ}, (∀ p ∈ Þ l y z, ū (!l) a (y / p) p = ū (!l) b (y / p) p) →
      ū l (a + 1) y z = ū l (b + 1) y z := fun {l a b y z} h ↦ by
    cases l <;> simp at h
    · rw [ů, ů]; congr 1; exact ď rfl fun p hp ↦ by rw [h p hp]
    · rw [ŷ, ŷ]; exact ď rfl fun p hp ↦ by rw [h p (by simpa using hp)]
  have g : ∀ {k : ℕ} {y z : ℝ} {p : ℕ}, (∀ T ⊆ Ý z, #T = k + 1 → y ≤ ∏ q ∈ T, (q : ℝ)) →
      p ∈ Ý z → ∀ T ⊆ Ý p, #T = k → y / p ≤ ∏ q ∈ T, (q : ℝ) := fun {k y z p} h hp T hT hc ↦ by
    have m := fun h ↦ υ (hT h)
    have := h (insert p T) (insert_subset hp (Û hT (Ś hp))) (by rw [ᾅ m, hc])
    rw [prod_insert m] at this; exact (div_le_iff₀' (by exact_mod_cast (Ü hp).pos)).2 this
  clear hy hr v; revert d
  induction r, A using Nat.le_induction generalizing c y z with
  | base =>
    intro d; refine e fun p hp ↦ ?_
    have j := à hp; have f : (0 : ℝ) < p :=Ð ((Ü j).pos)
    have w : ∀ q ∈ Ý p, y / p ≤ q := fun q hq ↦ by simpa using g d j {q} (singleton_subset_iff.2 hq) (card_singleton q)
    cases c
    · have x : (p : ℝ) ^ 3 < y := (Ĳ.1 hp).2.resolve_left È
      simp only [ᾕ, ŷ]
      refine ď rfl fun q hq ↦ absurd (w q hq) ?_
      rw [not_le, lt_div_iff₀' f]
      have o : (1 : ℝ) ≤ p :=Ð ((Ü j).one_lt.le)
      nlinarith [ŵ (ė hq) f, ῀ o (Ç: 2 ≤ 3)]
    · simp only [ᾟ, ů]; congr 1
      refine ď rfl fun q hq ↦ absurd (w q (à hq)) ?_
      have B : (q : ℝ) ^ 3 < y / p := (Ĳ.1 hq).2.resolve_left È
      have u : (1 : ℝ) ≤ q :=Ð ((Ü (Ĳ.1 hq).1).one_lt.le)
      exact Ñ (le_self_pow₀ u (Ç: 3 ≠ 0))
  | succ r _ ih => intro d; exact e fun p hp ↦ ih (y / p) (!c) p (g d (à hp))
lemma ϡ : ∃ e : ℝ, ∀ y ≥ e, ∀ (a : Bool) (r : ℕ) (z : ℝ),
    2 * log y / log (log y) < r + 2 →
      #((ç a y z).filter fun d ↦ #d.primeFactors ≤ r + 1) =
        #((ç a y z).filter fun d ↦ #d.primeFactors ≤ r) := by
  obtain ⟨e, c⟩ := Ἆ
  refine ⟨e, fun y hy a r z hr ↦ ?_⟩
  obtain ⟨h2, f⟩ := c y hy r hr
  congr 1; refine Ά fun d hd ↦ ⟨fun h ↦ ?_, fun h ↦ Û h (Nat.le_succ r)⟩
  by_contra hlt
  let g : (r + 1).factorial ≤ (#d.primeFactors + 1).factorial := Nat.factorial_le Æ
  let b := Ὥ (ò d) fun n hn ↦ (Ü (õ hd hn)).two_le
  rw [Ċ (ċ hd)] at b
  linarith [Ἇ hd (by split_ifs <;> omega), Û f ((Nat.cast_le (α := ℝ)).2 (Û g b))]
lemma Ž (z : ℝ) : 0 ≤ ϧ z := Ἐ fun _ _ ↦Ã
lemma ᾂ (n : ℕ) (z : ℝ) :
    ∑ p ∈ Ý z, ϧ p ^ n / n.factorial / p ≤ ϧ z ^ (n + 1) / (n + 1).factorial := by
  let e : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ (n + 1) + (n + 1) * a ^ n * b ≤ (a + b) ^ (n + 1) := fun {a b} ha hb ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have : 0 ≤ (k + 1 : ℝ) * a ^ k * b * b :=Ã
      exact (by push_cast; rw [pow_succ a (k + 1), pow_succ a k]; grind : _ ≤ (a + b) * (a ^ (k + 1) + (k + 1) * a ^ k * b)).trans <|
        (Ø ih Á).trans_eq Ä
  let d : ∀ s : Finset ℕ, ∑ p ∈ s, (∑ q ∈ s.filter (· < p), (q : ℝ)⁻¹) ^ n * (p : ℝ)⁻¹ ≤
      (∑ q ∈ s, (q : ℝ)⁻¹) ^ (n + 1) / (n + 1) := fun s ↦ by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s hlt ih =>
      let c := fun h ↦ lt_irrefl a (hlt a h)
      let g : (insert a s).filter (· < a) = s := by ext q; simp; exact ⟨fun ⟨h, hqa⟩ ↦ h.resolve_left hqa.ne, fun hq ↦ ⟨Or.inr hq, hlt q hq⟩⟩
      let f : ∑ p ∈ s, (∑ q ∈ (insert a s).filter (· < p), (q : ℝ)⁻¹) ^ n * (p : ℝ)⁻¹ =
          ∑ p ∈ s, (∑ q ∈ s.filter (· < p), (q : ℝ)⁻¹) ^ n * (p : ℝ)⁻¹ :=
        ď rfl fun p hp ↦ by rw [filter_insert, if_neg (ᾭ.2 (hlt p hp).le)]
      rw [sum_insert c, sum_insert c, g, f]
      let l : 0 ≤ ∑ q ∈ s, (q : ℝ)⁻¹ := Ἐ fun _ _ ↦Ã
      let j : (0 : ℝ) < n + 1 :=Ã
      refine (add_le_add_right ih _).trans ?_
      rw [add_comm ((a : ℝ)⁻¹), ÿ j, add_mul, ἶ _ j.ne']
      exact Ó (e l (Ã: (0 : ℝ) ≤ (a : ℝ)⁻¹))
  let m : ∑ p ∈ Ý z, ϧ p ^ n / p ≤ ϧ z ^ (n + 1) / (n + 1) :=
    (ď rfl fun p hp ↦ by rw [Ἒ hp, ϧ, ĸ]).trans_le (d (Ý z))
  exact (by rw [ᾤ]; exact ď rfl fun _ _ ↦ by ring : _ = (∑ p ∈ Ý z, ϧ p ^ n / p) / n.factorial).trans_le <|
    (ß m Ã).trans_eq (by rw [Nat.factorial_succ]; push_cast; rw [div_div, Ϩ])
lemma ἐ (a : Bool) (r : ℕ) (y z : ℝ) :
    ū a r y z ≤ ∑ l ∈ range r, if y < z ^ (l + 3) then ϧ z ^ (l + 1) / (Ģ (l + 1)) else 0 := by
  induction r generalizing a y z with
  | zero => simp
  | succ r ih =>
    have e : ∑ p ∈ Þ a y z, ū (!a) r (y / p) p / p ≤
        ∑ l ∈ range r, if y < z ^ (l + 1 + 3) then ϧ z ^ (l + 1 + 1) / (Ģ (l + 1 + 1)) else 0 := by
      refine (Û (đ à fun p _ _ ↦ Ē (῁ _ _ _ _) (Ĝ p))
        (Ĭ fun p _ ↦ ß (ih _ _ _) (Ĝ p))).trans ?_
      simp_rw [ᾤ]; rw [sum_comm]; refine Ĭ fun l _ ↦ ?_
      split_ifs with c
      · refine Û (Ĭ fun p _ ↦ ß ?_ (Ĝ p)) (ᾂ (l + 1) z)
        have := Ž p; split_ifs <;> [exact ø; positivity]
      · refine (ὐ fun p hp ↦ ?_).le
        rw [if_neg, ᾬ]; intro h; have b : (0 : ℝ) < p :=Ð ((Ü hp).pos)
        rw [ὑ b, ← pow_succ] at h; exact c (h.trans (pow_lt_pow_left₀ (ė hp) b.le Æ))
    have f : ∑ p ∈ (Ý z).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < y), R p / p ≤
        if y < z ^ (0 + 3) then ϧ z ^ (0 + 1) / (Ģ (0 + 1)) else 0 := by
      split_ifs with c
      · simp; refine Û (Ĭ fun p _ ↦ ?_) (đ (ὖ _ _) fun _ _ _ ↦ by positivity)
        let d : R p ≤ 1 := prod_le_one (fun q hq ↦ Α.2 <| ᾄ <| by exact_mod_cast (ó.1 hq).1.one_lt.le) fun q _ ↦ ὧ q
        rw [ĸ]; exact mul_le_of_le_one_left Ã d
      · refine (ὐ fun p hp ↦ ?_).le; rw [ë] at hp
        exact absurd ((ᾭ.1 hp.2).trans_lt (pow_lt_pow_left₀ (ė hp.1) (Ĝ p) À)) c
    rw [sum_range_succ']
    cases a
    · rw [ů]; exact ŗ e f
    · rw [ŷ, ← Ų, ← ᾱ (∑ p ∈ _, _ / _)]
      refine ŗ e ?_; have := Ž z; split_ifs <;> positivity
lemma Ϝ {X u : ℝ} (q : 0 ≤ X) (d : 0 < u) (h : 2 * exp 1 * X ≤ u)
    (s : Finset ℕ) (r : ∀ l ∈ s, u < l) :
    ∑ l ∈ s, X ^ l / (Ģ l) ≤ 2 * (exp 1 * X / u) ^ u := by
  set k := ⌊u⌋₊ + 1 with n
  let c : u < k := by rw [n]; push_cast; exact Ἦ u
  let b : ∀ l ∈ s, k ≤ l := fun l hl ↦ by rw [n, Nat.add_one_le_iff, Nat.floor_lt d.le]; exact r l hl
  let t : 2 * X ≤ k + 1 :=Ó (one_le_exp ᾇ)
  let m : (0 : ℝ) < (Ģ k) :=Ð (k.factorial_pos)
  let a : ∀ j, X ^ (k + j) / (Ģ (k + j)) ≤ X ^ k / (Ģ k) * (1 / 2) ^ j := fun j ↦ by
    let o : ((Ģ k) : ℝ) * ((k : ℝ) + 1) ^ j ≤ (Ģ (k + j)) :=Ð (Nat.factorial_mul_pow_le_factorial)
    exact Û (Ε (pow_nonneg q (k + j)) Ã o) <|
      (by rw [pow_add, div_pow]; field_simp : _ = X ^ k / (Ģ k) * (X / (k + 1)) ^ j).trans_le <|
        Ø (Ľ Ã ((ü Ã).2 Á) j) Ã
  let p : X ^ k / (Ģ k) ≤ (exp 1 * X / k) ^ k := by
    let g : (0 : ℝ) < k :=À
    let e := (ü m).1 (pow_div_factorial_le_exp _ g.le k)
    rw [div_pow, mul_pow, ← exp_nat_mul, mul_one, Ŋ m Ã]
    exact å (Ø e Ã) Ä
  set N := s.sup id + 1
  calc ∑ l ∈ s, X ^ l / (Ģ l)
      ≤ ∑ l ∈ s, X ^ k / (Ģ k) * (1 / 2) ^ (l - k) := Ĭ fun l hl ↦ by
        have := a (l - k); rwa [Nat.add_sub_cancel' (b l hl)] at this
    _ ≤ ∑ l ∈ Ico k N, X ^ k / (Ģ k) * (1 / 2) ^ (l - k) :=
        đ (fun l hl ↦ mem_Ico.2 ⟨b l hl, Nat.lt_succ_of_le (le_sup (f := id) hl)⟩)
          fun _ _ _ ↦Ã
    _ = X ^ k / (Ģ k) * ∑ j ∈ range (N - k), (1 / 2 : ℝ) ^ j := by rw [← mul_sum, sum_Ico_eq_sum_range]; simp
    _ ≤ X ^ k / (Ģ k) * 2 := by gcongr; exact sum_geometric_two_le _
    _ ≤ (exp 1 * X / k) ^ k * 2 :=Ë
    _ ≤ (exp 1 * X / u) ^ (k : ℝ) * 2 := by rw [Ἴ]; gcongr
    _ ≤ (exp 1 * X / u) ^ u * 2 := Ú
        (rpow_le_rpow_of_exponent_ge' Ã ((ϴ d).2 (Ó (Ď 1))) d.le c.le) Ç
    _ = 2 * (exp 1 * X / u) ^ u := Ϩ _ _
lemma ἀ {X u : ℝ} (b : 0 < X) (a : 0 < u) :
    (exp 1 * X / u) ^ u = exp (-(u * log u) + u * log X + u) := by
  rw [ũ Ã, Ť Ã a.ne', ś (Ď 1).ne' b.ne', log_exp]; ring_nf
lemma ὲ (a : Bool) (r : ℕ) {y s X : ℝ} (n : 1 < y) (hs : 2 < s)
    (k : ϧ (y ^ s⁻¹) ≤ X) (h : 2 * exp 1 * X ≤ s - 2) :
    ū a r y (y ^ s⁻¹) ≤ 2 * (exp 1 * X / (s - 2)) ^ (s - 2) := by
  have c : 0 < s :=À
  have j := one_lt_rpow n (inv_pos.2 c)
  have d : (y ^ s⁻¹) ^ (s - 2 + 2) ≤ y := by rw [sub_add_cancel, ← rpow_mul À, inv_mul_cancel₀ c.ne', rpow_one]
  refine Û (ἐ a r y _) ?_
  rw [← Š, show ∑ l ∈ (range r).filter (fun l ↦ y < (y ^ s⁻¹) ^ (l + 3)), ϧ (y ^ s⁻¹) ^ (l + 1) / (Ģ (l + 1)) =
      ∑ l ∈ ((range r).filter (fun l ↦ y < (y ^ s⁻¹) ^ (l + 3))).image (· + 1), ϧ (y ^ s⁻¹) ^ l / (Ģ l) from
    (sum_image (f := fun l ↦ ϧ (y ^ s⁻¹) ^ l / (Ģ l)) (g := (· + 1)) fun _ _ _ _ h ↦ Nat.succ.inj h).symm]
  refine Û (Ĭ fun l _ ↦ by have := Ž (y ^ s⁻¹); gcongr)
    (Ϝ (Û (Ž _) k) À h _ fun l hl ↦ ?_)
  obtain ⟨m, e, rfl⟩ := mem_image.1 hl; have b := (ë.1 e).2; rw [← Ἴ] at b
  have := (rpow_lt_rpow_left_iff j).1 (d.trans_lt b); push_cast at this; grind
lemma Ὗ (a : Ġ) : ∃ C : ℝ, ∀ z ≥ 2, ϧ z ≤ log (log z) + C := by
  obtain ⟨b, C, c⟩ := ᾩ a
  refine ⟨b + |C|, fun z hz ↦ ?_⟩
  let h1 := (ά (Á: (0 : ℝ) < z)).1
  let h2 := (ύ.1 (c z hz)).2
  let h3 := Û (Ú (le_abs_self C) (὿ z)) <|
    (Ø (ᾀ z) (ι C)).trans_eq (mul_one _)
  exact Á
lemma ὠ {a : Bool} {y z X u : ℝ} {k : ℕ} (n : 0 ≤ y)
    (o : (if a then 2 else 1) ≤ k) (m : 0 < u) (j : u < k) (q : ϧ z ≤ X)
    (h : 2 * exp 1 * X ≤ u) :
    (#((ç a y z).filter fun d ↦ k ≤ #d.primeFactors) : ℝ) ≤
      2 * y * (exp 1 * X / u) ^ u := by
  let g : ∀ (a : Bool) (y z : ℝ) (l : ℕ),
      ∑ d ∈ (ç a y z).filter (fun d ↦ #d.primeFactors = l), (d : ℝ)⁻¹ ≤ ϧ z ^ l / l.factorial := by
    intro a y z l
    induction l generalizing a y z with
    | zero =>
      rw [Š, ϐ]
      simp only [ᾚ, card_empty, ᾰ, Ἵ, inv_one, pow_zero, Nat.factorial_zero, div_one]
      refine (add_eq_left.2 (ὐ fun p hp ↦ ὐ fun e he ↦ ?_)).le
      rw [ĩ (Ü (à hp)) he, if_neg (Nat.succ_ne_zero _)]
    | succ l ih =>
      rw [Š, ϐ]
      simp only [ᾚ, card_empty, Ἵ, inv_one]
      rw [if_neg (Nat.succ_ne_zero l).symm, zero_add]
      calc _ = ∑ p ∈ Þ a y z, (∑ e ∈ (ç (!a) (y / p) p).filter
              (fun e ↦ #e.primeFactors = l), (e : ℝ)⁻¹) / p := ď rfl fun p hp ↦ by
            rw [Š, ᾤ]
            refine ď rfl fun e he ↦ ?_
            rw [ĩ (Ü (à hp)) he]
            simp only [add_left_inj]; split_ifs
            · push_cast; rw [mul_inv, ĸ, Ϩ]
            · simp
        _ ≤ ∑ p ∈ Þ a y z, ϧ p ^ l / (Ģ l) / p := by gcongr with p; exact ih _ _ _
        _ ≤ ∑ p ∈ Ý z, ϧ p ^ l / (Ģ l) / p :=
            đ à fun p _ _ ↦ by have := Ž p; exact Ã
        _ ≤ _ := ᾂ l z
  set D := (ç a y z).filter fun d ↦ k ≤ #d.primeFactors
  let f :=
    calc (#D : ℝ) = ∑ d ∈ D, (1 : ℝ) := by simp
      _ ≤ ∑ d ∈ D, y * (d : ℝ)⁻¹ := Ĭ fun d b ↦ by
          obtain ⟨b, c⟩ := ë.1 b
          rw [← ĸ, ÿ (Ð (Ř b)), ᾥ]
          exact (Ἇ b (Û o c)).le
      _ = y * ∑ l ∈ Icc k #(Ý z), ∑ d ∈ D.filter (fun d ↦ #d.primeFactors = l), (d : ℝ)⁻¹ := by
          rw [← mul_sum, sum_fiberwise_of_maps_to]
          intro d b; obtain ⟨b, c⟩ := ë.1 b
          exact mem_Icc.2 ⟨c, card_le_card (õ b)⟩
      _ ≤ y * ∑ l ∈ Icc k #(Ý z), ϧ z ^ l / (Ģ l) := by
          gcongr with l
          exact Û (đ (filter_subset_filter _ (ὖ _ _)) fun _ _ _ ↦ by grind)
            (g a y z l)
  refine f.trans ?_; rw [Ζ, mul_left_comm]
  exact Ø (Û (Ĭ fun l _ ↦ by have := Ž z; gcongr)
    (Ϝ ((Ž z).trans q) m h _ fun l hl ↦ j.trans_le (by exact_mod_cast (mem_Icc.1 hl).1))) n
end
section
open Real Set Filter Topology MeasureTheory Finset
lemma ᾶ {a b : ℝ} (c : a ≤ b) :
    ∑ p ∈ (Ý b).filter (fun p : ℕ => a ≤ p), R p / p = R a - R b := by
  let h := Ũ (Ý b) (fun p ↦ a ≤ (p : ℝ)) (fun p ↦ R p / p)
  have d : (Ý b).filter (fun p : ℕ ↦ ¬ a ≤ (p : ℝ)) = Ý a := by
    ext p; simp only [ë, ó, not_le]; exact ⟨fun ⟨⟨hp, _⟩, h⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦ ⟨⟨hp, h.trans_le c⟩, h⟩⟩
  rw [d] at h; have := ῰h a; have := ῰h b; grind
def ᾪ (lower : Bool) (y z : ℝ) : ℝ :=
  if lower then 0 else ∑ p ∈ (Ý z).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < y), R p / p
lemma ῰b (a : Bool) (y z : ℝ) : 0 ≤ ᾪ a y z := by
  unfold ᾪ; split_ifs; · exact ø
  · exact Ἐ fun p _ ↦ Ē (᾽ _) (Ĝ p)
lemma Ὦ (a : Bool) (r : ℕ) (y z : ℝ) :
    ū a (r + 1) y z = ∑ p ∈ Þ a y z, ū (!a) r (y / p) p / p + ᾪ a y z := by
  cases a <;> [exact ů r y z; simp [ŷ, ᾪ, Ų]]
end
section
open Real Set Filter Topology MeasureTheory Finset
lemma Ń (a : Bool) : 1 ≤ Ϧ a := by cases a <;> grind [Ϧ]
lemma ſ {s : ℝ} (a : 1 ≤ s) (y : ℝ) : 1 ≤ č s y :=
  one_le_rpow (Ñ (Υ (log y) a)) À
lemma ᾷ {s a : ℝ} (b : 1 ≤ s) (c : 1 ≤ a) (y : ℝ) :
    č (max s a) y ≤ č a y * č s y := by
  rcases ě s a with h | h
  · rw [ę h]; exact ή (Ñ (ſ c y)) (ſ b y)
  · rw [ï h]; exact le_mul_of_one_le_left (Ñ (ſ b y)) (ſ c y)
lemma ὡ {y : ℝ} {p : ℕ} (c : 1 < p) (b : (p : ℝ) < y) :
    (y / p) ^ (1 / (log y / log p - 1)) = p := by
  let a : (0 : ℝ) < p :=Ã
  let d := ţ.2 <| (one_lt_div (Č (Ð (c)))).2 (log_lt_log a b)
  rw [ũ (ϥ (a.trans b) a), ό (a.trans b) c, mul_one_div,
    mul_div_cancel_right₀ _ d.ne', ť a]
lemma Ş {a : Bool} {y s : ℝ} {p : ℕ} (d : 1 < y) (c : 1 ≤ s)
    (b : p ∈ Þ a y (y ^ (1 / s))) : (p : ℝ) < y :=
  (ė (à b)).trans_le <|
    (â d.le Ϥ c).trans_eq È
lemma ὢ {a : Bool} {y s : ℝ} {p : ℕ} (hy : 1 < y) (e : Ϧ a ≤ s)
    (d : p ∈ Þ a y (y ^ (1 / s))) : Ϧ (!a) ≤ log y / log p - 1 := by
  let b := Ü (à d)
  let c := Č (Ð (b.one_lt): (1 : ℝ) < p)
  cases a
  · let h := log_lt_log (by have := b.pos; positivity) ((Ĳ.1 d).2.resolve_left È)
    rw [ἧ] at h; have : 3 < log y / log p := (lt_div_iff₀ c).2 (by push_cast at h; grind)
    simp [Bool.not_false, Ϧ]; grind
  · change (2 : ℝ) ≤ s at e
    let h := log_lt_log (by have := b.pos; positivity) (ė (à d))
    rw [Ň À, lt_div_iff₀ À] at h
    have : s < log y / log p := (lt_div_iff₀ c).2 À
    simp [Bool.not_true, Ϧ]; grind
lemma ň {y : ℝ} (hy : 1 < y) : 0 < log (log (3 * y)) :=
  Č <| (lt_log_iff_exp_lt Á).2 (Ñ (Η))
lemma ῃ {y : ℝ} {p : ℕ} (j : 1 < y) (e : 1 < p) (b : (p : ℝ) < y)
    (l : y ^ (1 / Ű y) ≤ p) : log y / log p - 1 ≤ Ű (y / p) := by
  let a : (0 : ℝ) < p :=Ã
  let hℓ := ň j
  let c := (one_lt_div a).2 b
  let hℓ' := ň c
  let g : 0 < log (3 * (y / p)) := Č À
  let f : log (log (3 * (y / p))) ^ (11 / 5 : ℝ) ≤ log (log (3 * y)) ^ (11 / 5 : ℝ) :=
    Ὧ hℓ'.le (ì g (ì À
      (Ø (Ἠ À (Ð (e.le))) À))) À
  let d : log (log (3 * y)) ^ (11 / 5 : ℝ) ≤ log p := by
    have := ì (İ À _) l
    rwa [Ň À, Ű, ὸ (Č j).ne'] at this
  let k : 0 < log y / log p - 1 := ţ.2 <| (one_lt_div (Č (Ð (e)))).2 (log_lt_log a b)
  rw [Ű, ό À e, ÿ (İ hℓ' _)]
  exact å (Ø (Û f d) k.le) (Ϩ _ _)
lemma ῄ {y Y : ℝ} (e : 1 < y) (b : y ≤ Y) : Ű y ≤ log Y / log (log 3) ^ (11 / 5 : ℝ) := by
  let d := ľ; let a := Č d
  let c : log (log 3) ^ (11 / 5 : ℝ) ≤ log (log (3 * y)) ^ (11 / 5 : ℝ) :=
    Ὧ a.le (ì À (ì À À)) À
  exact Û (Ε (Č e).le (İ a _) c)
    (ß (ì À b) (İ a _).le)
lemma Ἥ : ∀ᶠ y : ℝ in atTop, 1 ≤ log (log y) :=
  (Ī.comp Ī).eventually (í 1)
lemma ϰ (K : ℝ) : ∀ᶠ y : ℝ in atTop,
    K * Ű y ^ 2 * log y ^ 3 * ù (y ^ (1 / Ű y)) ≤ 1 := by
  let b : Tendsto (fun ℓ ↦ 5 * ℓ - ΢κ * ℓ ^ (11 / 10 : ℝ)) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
    filter_upwards [(ᾲ (À: (0 : ℝ) < 1 / 10)).eventually (í (6 / ΢κ)),
      ζ (0 : ℝ)] with ℓ h hℓ
    rw [show ℓ ^ (11 / 10 : ℝ) = ℓ * ℓ ^ (1 / 10 : ℝ) by rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by grind, rpow_add hℓ, rpow_one]]
    exact Ó ((ü ΢κ_pos).1 h)
  have j : Tendsto (fun y : ℝ ↦ log y ^ 5 * ù (y ^ (1 / Ű y))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ἁ
      (tendsto_exp_atBot.comp (b.comp Ĉ)) ?_ ?_
    · filter_upwards [ζ (1 : ℝ)] with y hy
      have := Č hy; have := ġ (y ^ (1 / Ű y)); exact Ã
    · filter_upwards [ζ (1 : ℝ)] with y hy
      let a := Č hy; let hℓ := ň hy
      let e : log y ≤ exp (log (log (3 * y))) := by
        rw [ť (Ò (ľ) (ì Ç (Á: (3 : ℝ) ≤ 3 * y))), ś Ç Á]
        exact Ñ (ľ)
      let f : ù (y ^ (1 / Ű y)) = exp (-΢κ * log (log (3 * y)) ^ (11 / 10 : ℝ)) := by
        rw [ù, Ň À, Ű, ὸ a.ne', sqrt_eq_rpow, ← rpow_mul hℓ.le]; grind
      simp only [Function.comp]
      rw [f, ὇, Ħ, ← Ἶ]
      exact Ú (å (Ľ a.le e 5) (by rw [← exp_nat_mul]; grind)) (Ď _).le
  filter_upwards [j.eventually (ᾳ (Ã: (0 : ℝ) < 1 / (|K| + 1))),
    ζ (1 : ℝ), Ĉ.eventually (í (1 : ℝ))] with y h1 hy hℓ
  let a := Č hy; let hξ0 : 0 ≤ Ű y := Ē a.le (rpow_nonneg (ň hy).le _)
  let hξL : Ű y ≤ log y := Ἠ a.le (one_le_rpow hℓ À)
  let c := ġ (y ^ (1 / Ű y))
  let d : Ű y ^ 2 * log y ^ 3 ≤ log y ^ 5 := by
    calc Ű y ^ 2 * log y ^ 3 ≤ log y ^ 2 * log y ^ 3 := by gcongr
      _ = log y ^ 5 :=Ä
  let g :=
    (Ø h1 (ι K)).trans (ö (mul_one_div _ _) ((ϴ À).2 À))
  exact (show K * Ű y ^ 2 * log y ^ 3 * ù (y ^ (1 / Ű y)) ≤ |K| * (Ű y ^ 2 * log y ^ 3) * ù (y ^ (1 / Ű y)) by
    rw [Ζ K]; exact Ú (Ú (le_abs_self K) Ã) c.le).trans <|
    (Ú (Ø d (ι K)) c.le).trans (by rw [Ζ]; exact g)
lemma Ἳ (C : ℝ) (hC : 0 ≤ C) : ∀ᶠ y : ℝ in atTop,
    č (exp 32) y * (1 + C * Ű y ^ 2 * ù (y ^ (1 / Ű y))) ≤
      1 + log (log y) ^ 2 / (12 * log y ^ 2) := by
  set A := 5 * exp 32 * (exp 32 ^ 2 * 32 ^ 5) with l
  let c := tendsto_pow_atTop (α := ℝ) ὏
  filter_upwards [ϰ (2 * C), Ī.eventually (í (1 : ℝ)),
    (c.comp Ī).eventually (í (A + 1)),
    (c.comp (Ī.comp Ī)).eventually (í (12 * (2 * A + 1)))]
    with y hPNT hL1 hL2 hΛ
  simp at hL2 hΛ
  set L := log y; set b := C * Ű y ^ 2 * ù (y ^ (1 / Ű y))
  let hL : 0 < L :=À
  let e : 0 ≤ b := by have := ġ (y ^ (1 / Ű y)); exact Ã
  let k : b * L ^ 2 ≤ 1 / 2 :=
    (Ø (῀ hL1 (À: 2 ≤ 3)) e).trans
      (by linarith [hPNT, show 2 * (b * L ^ 3) = 2 * C * Ű y ^ 2 * log y ^ 3 * ù (y ^ (1 / Ű y)) by dsimp [b, L]; ring])
  let hδ : č (exp 32) y ≤ exp (A / L ^ 2) := by
    rw [č, log_exp, ũ Ã, ģ]
    let a : log (1 + exp 32 ^ 2 * 32 ^ 5 / L ^ 2) ≤ exp 32 ^ 2 * 32 ^ 5 / L ^ 2 := by
      exact Ñ (é (Ã:0 < 1 + exp 32 ^ 2 * 32 ^ 5 / L ^ 2))
    exact å (Ú a Ã) (by rw [l]; ring)
  set v := A / L ^ 2 + b
  let f : 0 ≤ v :=Ã
  let j : v * L ^ 2 ≤ A + 1 / 2 := ö (show v * L ^ 2 = A + b * L ^ 2 by dsimp [v]; field_simp) À
  let g : v ≤ 1 := le_of_mul_le_mul_right (Á: v * L ^ 2 ≤ 1 * L ^ 2) Ã
  let d : exp v ≤ 1 + 2 * v := by
    have := (ύ.1 (abs_exp_sub_one_sub_id_le (by rw [ᾞ f]; exact g))).2; exact Â
  let m : 2 * v ≤ log (log y) ^ 2 / (12 * L ^ 2) := (ÿ Ã).2 Â
  exact Û (ķ hδ (by simpa [add_comm] using œ b) À (Ď _).le) <|
    (Ħ _ _).symm ▸ d.trans À
lemma ἑ : ∃ R : ℝ, ∀ y ≥ R,
    let L := log y; let m := log (log (3 * y)); let ξ := Ű y; let a := log m
    3 ≤ y ∧ 1 < y ∧ 100 ≤ m ∧ 100 ≤ a ∧ 100 ≤ m ^ (1 / 5 : ℝ) ∧
    log L ≤ m ∧ m - 1 ≤ log L ∧ 24 * m ≤ ξ ∧ 16 * m ^ 2 ≤ L ∧
    log ξ ≤ m ∧ 2 ≤ y ^ (1 / ξ) ∧
    ∀ (lower : Bool) (s : ℝ), Ϧ lower ≤ s → s ≤ ξ →
      exp (-(ξ * log ξ) + 3 / 2 * ξ * a) ≤ č s y * á lower s := by
  obtain ⟨C, N⟩ := ῂ; obtain ⟨Έ, T⟩ := Ν
  set q := max C 0; set c := max 100 (max (2 * (q + 5 * log 128)) q)
  let W : ∀ (l : Bool) (t : ℝ), 3 ≤ t → exp (-(t * log t) - t * log (log t) - q * t) ≤ á l t := fun l t ht ↦ by
    rw [Ἅ]; exact Û (ģ.2 (Ó (ē C 0))) (N _ t ht)
  let G : ∀ᶠ x : ℝ in atTop, (c + 10) + 8 * log x ≤ x := by
    filter_upwards [isLittleO_log_id_atTop.bound (Ç: (0 : ℝ) < 1 / 16), í (2 * (c + 10)), í (1 : ℝ)] with x Z h1 Y
    rw [š (Ė Y), id, š Á] at Z; exact Á
  obtain ⟨R, K⟩ := Ŝ.1 <| (í (3 : ℝ)).and <| (í Έ).and <|
    (Ĉ.eventually (í c)).and <| ((Ī.comp Ĉ).eventually (í c)).and <|
    (((ᾲ (Ç: (0 : ℝ) < 1 / 5)).comp Ĉ).eventually (í c)).and <| Ĉ.eventually G
  refine ⟨R, fun y hy ↦ ?_⟩
  obtain ⟨F, z, E, e, hμU, H⟩ := K y hy; simp only [Function.comp] at e hμU
  obtain ⟨n, -, -, M⟩ := T y z
  set L := log y; set m := log (log (3 * y)); set ξ := Ű y; set a := log m
  let d := Č n; let f := ň n; let hξ0 : 0 < ξ := ϥ d (İ f _)
  let b : 100 ≤ c := ē _ _; let X : 0 ≤ q := ð _ _
  let o : log (3 * y) = log 3 + L := ś Ç Á
  let hℓ1 : log L ≤ m := ì d (by rw [o]; linarith [ľ])
  let hℓ2 : m - 1 ≤ log L := by
    have := ì (by rw [o]; linarith [ľ]) (show log (3 * y) ≤ exp 1 * L by rw [o]; nlinarith [ì Ç F, œ (1 : ℝ)])
    rw [ś (Ď 1).ne' d.ne', log_exp] at this; exact Á
  let vξ : log ξ = log L - 11 / 5 * a := by rw [show ξ = L / m ^ (11 / 5 : ℝ) from rfl, Ť d.ne' (İ f _).ne', log_rpow f]
  let J : 24 * m ≤ ξ := (log_le_log_iff Ã hξ0).1 (by rw [ś Ç f.ne']; linarith [é (Ç: (0 : ℝ) < 24)])
  let P : 16 * m ^ 2 ≤ L := (log_le_log_iff Ã d).1 (by rw [ś Ç Ã, ἧ]; push_cast; linarith [é (Ç: (0 : ℝ) < 16)])
  let Ὲ : m / 2 ≤ log (ξ / 2) := by rw [Ť hξ0.ne' ϣ.ne']; exact Ñ (é ϣ)
  let h9 : 4 * a + c ≤ log ξ :=À
  let u : log ξ ≤ m :=À
  refine ⟨F, n, Û b E, Û b e, Û b hμU, hℓ1, hℓ2, J, P, u, M, fun lower s hs hsξ ↦ ?_⟩
  let A := Û (Ń lower) hs
  let r : ∀ t, 3 ≤ t → t ≤ ξ → log (log t) ≤ a := fun t ht htξ ↦ ì (Č Á) (Û (ì Á htξ) u)
  let Y := Û (Û (ē _ _) (ð _ _)) e
  let V : q ≤ c := Û (ð _ _) (ð _ _)
  rcases Ἑ s (ξ / 2) with k | k
  · set p := max s 3; let j : 3 ≤ p := ð s 3; let B : p ≤ ξ / 2 := ᾮ k Á
    have : p * log p ≤ ξ / 2 * log ξ := ķ B (ì Á Á) (Ė Á) Á
    have := r p j Á
    exact Û (ģ.2 Â) <| Û (W lower p j) <|
      (ἇ lower (ē _ _)).trans <| le_mul_of_one_le_left (ĕ lower s).le (ſ A y)
  · let D : 3 ≤ s := by linarith
    let hδ : exp (s * (3 * a - 5 * log 128)) ≤ č s y := by
      set w := ξ ^ 2 * m ^ 5 / (128 * L ^ 2)
      let g : 0 < w :=Ã
      let Z : w ≤ s ^ 2 * log s ^ 5 / L ^ 2 := by
        have := Û Ὲ (ì Á k.le)
        exact ö (Ä: w = (ξ / 2) ^ 2 * (m / 2) ^ 5 / L ^ 2) Ë
      let Q : 5 * log w = 3 * a - 5 * log 128 := by
        rw [Ť Ã Ã, ś Ã Ã, ś Ç Ã, ἧ, ἧ, ἧ, vξ]; exact É
      exact ö (show exp (s * (3 * a - 5 * log 128)) = w ^ (5 * s) by rw [ũ g, ← Q]; congr 1; ring) <| Ὧ g.le Á Á
    let S : exp (-(s * log s) - s * a - q * s) ≤ á lower s := Û (ģ.2 (Ó (r s D hsξ))) (W lower s D)
    have := ì Á hsξ; have := Ė (Ç: (1 : ℝ) ≤ 128)
    exact Û (ģ.2 Â) <| (Ħ _ _).symm ▸ ķ hδ S (Ď _).le (Ņ A y).le
lemma ῰f (d : Ġ) : ∃ C, 0 ≤ C ∧ ∀ (a : Bool) (y s : ℝ), 1 < y → Ϧ a ≤ s →
    s ≤ Ű y → 3 ≤ Ű y → 2 ≤ y ^ (1 / Ű y) →
    ∑ p ∈ (Þ a y (y ^ (1 / s))).filter (fun p : ℕ ↦ y ^ (1 / Ű y) ≤ p),
        Ļ (!a) (log y / log p - 1) / (p * log (y / p)) ≤
      (Ļ a s - (if a then 0 else max (3 - s) 0)) / log y +
        C * s ^ 2 * á a s * ù (y ^ (1 / Ű y)) / log y := by
  obtain ⟨C, c, m⟩ := ῰m d
  refine ⟨432 * C, by grind, fun a y s hy hs hsξ hξ3 hw2 ↦ ?_⟩
  let g := Č hy; let j := Û (Ń a) hs; let e := ġ (y ^ (1 / Ű y))
  cases a
  · simp only [ᾕ, Ἀ, ἂ, ite_false]
    have f : (Þ false y (y ^ (1 / s))).filter (fun p : ℕ ↦ y ^ (1 / Ű y) ≤ p) =
        (Ý (y ^ (1 / max s 3))).filter (fun p : ℕ ↦ y ^ (1 / Ű y) ≤ p) := by
      ext p; simp only [ë, Ĳ, ó, ἂ, false_or]
      rw [ϔ hy À (ĺ p)]; tauto
    rw [f]
    let hα : max s 3 ≤ Ű y := ᾮ hsξ hξ3
    refine (m Ĥ y (max s 3) (Ű y) hy À hα hw2
      (ἃ.antitoneOn _) (fun t _ ↦ (Ὑ t).le)).trans (ŗ ?_ ?_)
    · let b : ∫ t in max s 3..Ű y, Ĥ (t - 1) / (t - 1) ≤ ∫ t in Ioi (max s 3), Ĥ (t - 1) / (t - 1) := by
        rw [ϩ hα]
        exact setIntegral_mono_set (ϑ (ð s 3))
          (ae_restrict_of_forall_mem ŕ fun t ht ↦ Ē (Ὑ _).le (Ò (ht.out) (ð s 3))) Ioc_subset_Ioi_self.eventuallyLE
      exact ß (Ñ (Ἣ s)) g.le
    · let l := ἟ true false (À: 1 ≤ max s 3)
      let o : á false (max s 3) = á false s := by
        rcases ě s 3 with h | h
        · rw [ę h, ń ø, ń h]
        · rw [ï h]
      rw [Ἀ, o] at l
      let n : max s 3 ^ 2 ≤ 9 * s ^ 2 := by rcases ě s 3 with h | h <;> [rw [ę h]; rw [ï h]] <;> nlinarith
      let k := ĕ false s
      exact ß (å (Ú (Ø (Â: Ĥ (max s 3 - 1) ≤ 432 * s ^ 2 * á false s) c) e.le) Ä) g.le
  · simp only [ᾟ, Ų, ᾰ, ὓ]
    refine Û (m (Ļ false) y s (Ű y) hy hs hsξ hw2 ((ώ false).antitoneOn _) (fun t _ ↦ ἖ false t)) (ŗ ?_ ?_)
    · let b : ∫ t in s..Ű y, Ļ false (t - 1) / (t - 1) ≤ ∫ t in Ioi s, Ļ false (t - 1) / (t - 1) := by
        rw [ϩ hsξ]
        exact setIntegral_mono_set (ϱ hs)
          (ae_restrict_of_forall_mem ŕ fun t ht ↦ Ē (἖ _ _) À) Ioc_subset_Ioi_self.eventuallyLE
      rw [Ἀ, ἡ hs]; exact ß b g.le
    · let l := ἟ false true j; let k := ĕ true s
      exact ß (å (Ú (Ø (Â: Ļ false (s - 1) ≤ 432 * s ^ 2 * á true s) c) e.le) Ä) g.le
lemma ῰g {c b : ℝ} (t : ∀ z ≥ 2, |R z * log z - c| ≤ b * ù z) {a : Bool} {y s : ℝ}
    (j : 1 < y) (r : Ϧ a ≤ s) (rξ : s ≤ Ű y) (hξ3 : 3 ≤ Ű y) (k : 2 ≤ y ^ (1 / Ű y)) :
    ᾪ a y (y ^ (1 / s)) ≤ (if a then 0 else c * max (3 - s) 0 / log y) +
      6 * b * s ^ 2 * á a s * ù (y ^ (1 / Ű y)) / log y := by
  let e := Δ (Û (ι _) (t 2 ø)) (ġ 2)
  let n := Č j; let v := Û (Ń a) r; let l := ġ (y ^ (1 / Ű y))
  let m : 0 ≤ 6 * b * s ^ 2 * á a s * ù (y ^ (1 / Ű y)) / log y := by
    have := ĕ a s; exact Ã
  cases a
  · simp only [ἂ, ite_false]
    let f : ∀ p : ℕ, ¬ (p : ℝ) ^ 3 < y ↔ y ^ (1 / 3 : ℝ) ≤ p := fun p ↦ by
      rw [ᾭ, one_div, rpow_inv_le_iff_of_pos À (Ĝ p) À]; norm_cast
    rcases ě 3 s with o | o
    · have : ᾪ false y (y ^ (1 / s)) = 0 := by
        rw [ᾪ, ite_eq_right_iff.2 È]
        refine ὐ fun p hp ↦ ?_
        rw [ë, ó] at hp
        exact absurd ((f p).1 hp.2) (not_le.2 (hp.1.2.trans_le (â j.le À o)))
      rw [this, ę À]; simpa using m
    · rw [ᾪ, ite_eq_right_iff.2 È, Ά fun p _ ↦ f p,
        ᾶ (â j.le À o), ï À, ń o]
      let d := â j.le À hξ3
      let g := â j.le À rξ
      let w := (ύ.1 (t _ (Û k d))).2; let A := (ύ.1 (t _ (Û k g))).1
      rw [Ň À] at w A
      let e1 := ž À d; let e2 := ž À g
      let x : R (y ^ (1 / 3 : ℝ)) ≤ 3 * (c + b * ù (y ^ (1 / Ű y))) / log y := (ÿ n).2 Â
      let B : s * (c - b * ù (y ^ (1 / Ű y))) / log y ≤ R (y ^ (1 / s)) := (ü n).2 <| by
        let q : c - b * ù (y ^ (1 / Ű y)) ≤ R (y ^ (1 / s)) * (log y / s) :=Â
        have := Ø q (À: (0 : ℝ) ≤ s)
        rwa [show s * (R (y ^ (1 / s)) * (log y / s)) = R (y ^ (1 / s)) * log y by field_simp] at this
      let u : 3 * (c + b * ù (y ^ (1 / Ű y))) / log y - s * (c - b * ù (y ^ (1 / Ű y))) / log y ≤
          c * (3 - s) / log y + 6 * b * ù (y ^ (1 / Ű y)) / log y := by
        rw [← sub_div, ← add_div]; refine ß ?_ n.le
        exact Ó (þ (þ e l.le) (Á: (0 : ℝ) ≤ 3 - s))
      have : 6 * b * ù (y ^ (1 / Ű y)) ≤ 6 * b * s ^ 2 * 1 * ù (y ^ (1 / Ű y)) := by
        nlinarith [show (1 : ℝ) ≤ s ^ 2 by nlinarith, þ e l.le]
      exact Û (À: R (y ^ (1 / 3 : ℝ)) - R (y ^ (1 / s)) ≤ _) (ŗ ø (ß this n.le))
  · simp only [ᾪ, ᾰ, zero_add]; exact m
lemma ᾫ (A : Ġ)
    (Φ : ℕ → Bool → ℝ → ℝ → ℝ) (M : Bool → ℝ → ℝ → ℝ)
    (R : ∀ l y s, 1 < y → 0 ≤ M l y s)
    (k : ∃ c, ∀ y ≥ c, ∀ (l : Bool) (r : ℕ) (s : ℝ), 1 < y → Ϧ l ≤ s → s ≤ Ű y →
      2 * log y / log (log y) < (r : ℝ) + 2 → Φ (r + 1) l y s = Φ r l y s)
    (n : ∀ Y > 1, ∃ B ≥ 0, ∀ (r : ℕ) (l : Bool) (y s : ℝ), 1 < y → y ≤ Y → Ϧ l ≤ s → s ≤ Ű y → Φ r l y s ≤ B)
    (u : ∃ c, ∀ y ≥ c, ∀ (l : Bool) (s : ℝ), Ϧ l ≤ s → s ≤ Ű y → Φ 0 l y s ≤ č s y * á l s / log y ^ 4)
    (v : ∃ c o, 0 ≤ o ∧ ∀ y ≥ c, ∀ (r : ℕ) (l : Bool) (s : ℝ), Ϧ l ≤ s → s ≤ Ű y →
      ∃ T ⊆ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ y ^ (1 / Ű y) ≤ p),
        Φ (r + 1) l y s ≤ M l y s + č s y * á l s / log y ^ 4 +
          o * s ^ 2 * á l s * ù (y ^ (1 / Ű y)) / log y +
          ∑ p ∈ T, (Φ r (!l) (y / p) (log y / log p - 1) - M (!l) (y / p) (log y / log p - 1)) / p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (l : Bool) (y s : ℝ), 1 < y → Ϧ l ≤ s → s ≤ Ű y →
      Φ r l y s ≤ M l y s + K * č s y * á l s / log y ^ 2 := by
  obtain ⟨῜, ῠ⟩ := k; obtain ⟨ῤ, Ὶ⟩ := u; obtain ⟨Ί, o, ῕, ῏⟩ := v
  obtain ⟨ῑ, ῥ, x, ῌ⟩ := ῰n A; obtain ⟨῞, Ῠ⟩ := Ν
  obtain ⟨Έ, ῐ⟩ := Ŝ.1 ((Ἥ.and (Ἳ ῑ x)).and (ϰ o))
  set c := max (max (max ῥ ῜) (max ῞ (max ῤ Ί))) (max Έ 3)
  let ῔ : 1 < c := Ŷ Ç (ό (ð Έ 3) (ð _ _))
  obtain ⟨B, ῖ, ΰ⟩ := n c ῔
  set Ξ := log c / log (log 3) ^ (11 / 5 : ℝ)
  set K := max 24 (6 * B * log c ^ 2 / ñ Ξ)
  let H : 24 ≤ K := ē _ _
  let U : 1 ≤ K :=Á
  let f : ∀ {y a : ℝ}, c < y → a ≤ c → a ≤ y := fun hy ha ↦ Û ha hy.le
  suffices ∀ (r : ℕ) (l : Bool) (y s : ℝ), 1 < y → Ϧ l ≤ s → s ≤ Ű y →
      Φ r l y s ≤ M l y s + K * (((r : ℝ) + 1) / (r + 2)) * č s y * á l s / log y ^ 2 by
    refine ⟨K, U, fun r l y s hy hs hsξ ↦ Û (this r l y s hy hs hsξ) ?_⟩
    let m : ((r : ℝ) + 1) / (r + 2) ≤ 1 := (ϴ Ã).2 Á
    have := (Ņ (Û (Ń l) hs) y).le; have := (ĕ l s).le; have := Č hy
    gcongr; exact (ὴ Á m)
  let Q : ∀ (r : ℕ) (l : Bool) (y s : ℝ), 1 < y → y ≤ c → Ϧ l ≤ s → s ≤ Ű y →
      Φ r l y s ≤ M l y s + K * (((r : ℝ) + 1) / (r + 2)) * č s y * á l s / log y ^ 2 := by
    intro r l y s hy b hs hsξ
    let Ὴ := Č hy; let d := Û (Ń l) hs; let ῗΞ := Œ Ξ
    let ῡ : ñ Ξ / 3 ≤ á l s := Û (ß (ŝ (Û hsξ (ῄ hy b))) Ç) (Ἄ l s).1
    let hφ : (1 : ℝ) / 2 ≤ ((r : ℝ) + 1) / (r + 2) := (Ŋ ϣ Ã).2 Á
    let m : B ≤ K * ((1 / 2) * (ñ Ξ / 3)) / log c ^ 2 := by
      let Z : 6 * B * log c ^ 2 ≤ K * ñ Ξ := (ü ῗΞ).1 (ð _ _)
      rw [ÿ (by have := Č ῔; positivity)]; exact Á
    let q : K * ((1 / 2) * (ñ Ξ / 3)) ≤ K * (((r : ℝ) + 1) / (r + 2)) * č s y * á l s := by
      let hδ := ſ d y; have := ĕ l s
      exact (Ø (ķ hφ (Â: ñ Ξ / 3 ≤ č s y * á l s) Ã Ã)
        Á).trans_eq Ä
    let ῎ : log y ^ 2 ≤ log c ^ 2 := Ľ Ὴ.le (ì Á b) 2
    linarith [ΰ r l y s hy b hs hsξ, R l y s hy, Û m (div_le_div₀ (ό Ã q) q Ã ῎)]
  intro r; induction r with
  | zero =>
    intro l y s hy hs hsξ
    rcases Ἑ y c with b | b
    · exact Q 0 l y s hy b hs hsξ
    let Ὲ := f b (ό (ð Έ 3) (ð _ _))
    let ῝ : 1 ≤ log y :=Ò (ì Ç Ὲ) (ľ)
    let g : 0 ≤ č s y * á l s / log y ^ 2 := by have := Ņ (Û (Ń l) hs) y; have := ĕ l s; exact Ã
    let m : č s y * á l s / log y ^ 4 ≤ K * (((0 : ℕ) + 1 : ℝ) / ((0 : ℕ) + 2)) * č s y * á l s / log y ^ 2 := by
      let Ή : (1 : ℝ) ≤ log y ^ 2 :=Â
      exact ö (Ä: _ = (č s y * á l s / log y ^ 2) / log y ^ 2) <|
        (Ἠ g Ή).trans <| å (Â: _ ≤ K * (1 / 2) * (č s y * á l s / log y ^ 2)) É
    linarith [Ὶ y (f b (by simp [c])) l s hs hsξ, R l y s hy]
  | succ r IH =>
    intro l y s hy hs hsξ
    rcases Ἑ y c with b | b
    · exact Q (r + 1) l y s hy b hs hsξ
    let Ὴ := Č hy; let d := Û (Ń l) hs
    by_cases hdeep : 2 * log y / log (log y) < (r : ℝ) + 2
    · rw [ῠ y (f b (by simp [c])) l r s hy hs hsξ hdeep]
      let hφ : ((r : ℝ) + 1) / (r + 2) ≤ (((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2) := by
        push_cast; rw [Ŋ Ã Ã]; exact Â
      have := (Ņ d y).le; have := (ĕ l s).le
      exact Û (IH l y s hy hs hsξ) Ë
    · obtain ⟨⟨hΛ, hδ⟩, Z⟩ := ῐ y (f b (by simp [c]))
      obtain ⟨T, P, J⟩ := ῏ y (f b (by simp [c])) r l s hs hsξ
      set L := log y; set ξ := Ű y; set w := y ^ (1 / ξ); set Λ := log (log y); set G := á l s
      set D := č s y * G / L ^ 2; set ε := Λ ^ 2 / (12 * L ^ 2); set φ : ℝ := ((r : ℝ) + 1) / (r + 2)
      let g : 0 ≤ D := by have := Ņ d y; have := ĕ l s; exact Ã
      let hφ1 : φ ≤ 1 := (ϴ Ã).2 Á
      let ῦ : o * s ^ 2 * G * ù w / L ≤ D / L ^ 2 := by
        let hξ0 : 0 < ξ :=Ò (d) (hsξ)
        let N : s ^ 2 ≤ ξ ^ 2 :=Ë
        let ῢ := ġ w; let ῡ := ĕ l s; let hδs := ſ d y
        rw [show D / L ^ 2 = č s y * G / L ^ 4 by dsimp [D]; ring, Ŋ Ὴ Ã]
        calc o * s ^ 2 * G * ù w * L ^ 4 = G * (o * s ^ 2 * L ^ 3 * ù w) * L := by ring
          _ ≤ G * (o * ξ ^ 2 * L ^ 3 * ù w) * L :=Ë
          _ ≤ G * 1 * L :=Ë
          _ ≤ č s y * G * L := by simpa [Ζ] using Ú hδs Ã
      let Ῐ : ∑ p ∈ T, (Φ r (!l) (y / p) (L / log p - 1) - M (!l) (y / p) (L / log p - 1)) / p ≤ K * φ * D * (1 + ε) := by
        set S : ℕ → ℝ := fun p ↦ č (L / log p - 1) (y / p) * á (!l) (L / log p - 1) / (p * log (y / p) ^ 2)
        let m : ∑ p ∈ T, (Φ r (!l) (y / p) (L / log p - 1) - M (!l) (y / p) (L / log p - 1)) / p ≤
            K * φ * ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p), S p := by
          rw [mul_sum]
          refine Û (Ĭ fun p hp ↦ ?_) (đ P fun p hp _ ↦ ?_)
          · obtain ⟨t, ῍⟩ := ë.1 (P hp)
            let C := Ş hy d t
            let V := (Ü (à t)).one_lt
            let ΐ := IH (!l) (y / p) (L / log p - 1) ((one_lt_div Ã).2 C) (ὢ hy hs t) (ῃ hy V C ῍)
            exact å (ß (sub_le_iff_le_add'.2 ΐ) (Ĝ p)) (by dsimp [S, φ]; field_simp)
          · let ῒ := ὢ hy hs (ë.1 hp).1
            have := Ņ (Û (Ń _) ῒ) (y / p); have := ĕ (!l) (L / log p - 1)
            dsimp [S, φ]; exact Ã
        let F := ῌ l y s (f b (by simp [c])) hs
        let E := ᾷ d (one_le_exp (Ç: (0 : ℝ) ≤ 32)) y
        let ῧ : 0 ≤ 1 + ῑ * ξ ^ 2 * ù w := by have := ġ w; exact Ã
        have Ῑ : ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p), S p ≤ D * (1 + ε) :=
          F.trans <| Û (Ú (ß (Ú E (ĕ l s).le) Ã) ῧ) <|
            (by dsimp [D]; ring : _ = D * (č (exp 32) y * (1 + ῑ * ξ ^ 2 * ù w))).trans_le <| Ø hδ g
        exact Û m <| å (Ø Ῑ Ã) Ä
      let z : 2 * ε ≤ (((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2) - φ := by
        let ῟ : ((r : ℝ) + 2) * Λ ≤ 2 * L := (ÿ Á).1 (ᾭ.1 hdeep)
        let N : ((r : ℝ) + 2) * (r + 3) * Λ ^ 2 ≤ 6 * L ^ 2 := by
          let m : ((r : ℝ) + 2) ^ 2 * Λ ^ 2 ≤ 4 * L ^ 2 := by
            have := Ľ Ã ῟ 2; ring_nf at this ⊢; exact Á
          exact Â
        let e : (((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2) - φ = 1 / ((r + 2) * (r + 3)) := by dsimp [φ]; push_cast; exact Å
        rw [e, ÿ Ã, show 2 * ε * ((r + 2) * (r + 3)) = ((r + 2) * (r + 3) * Λ ^ 2) / (6 * L ^ 2) by dsimp [ε]; field_simp; ring]
        exact (ϴ Ã).2 N
      let W : 2 * (D / L ^ 2) ≤ K * ε * D := by
        let hεL : 1 / (12 * L ^ 2) ≤ ε := ß Â Ã
        have : 2 / L ^ 2 ≤ K * ε := ö (show 2 / L ^ 2 = 24 * (1 / (12 * L ^ 2)) by ring) (ķ H hεL Ã Á)
        exact ö (show 2 * (D / L ^ 2) = 2 / L ^ 2 * D by ring) (Ú this g)
      let j : 2 * (D / L ^ 2) + K * φ * D * (1 + ε) ≤ K * ((((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2)) * D := by
        let hε0 : 0 ≤ ε :=Ã
        let hφ1 : φ ≤ 1 := div_le_one_of_le₀ Á Ã
        let m : ε + φ * (1 + ε) ≤ (((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2) := by nlinarith only [z, hφ1, hε0]
        exact Û (ŗ W ø) <| ö (show K * ε * D + K * φ * D * (1 + ε) = K * (ε + φ * (1 + ε)) * D by ring) <|
          Ú (Ø m Á) g
      let X : č s y * G / L ^ 4 = D / L ^ 2 := by dsimp [D]; ring
      exact Û (Û J (ŗ (ŗ (ŗ ø (X ▸ ø)) ῦ) Ῐ)) <|
        (show M l y s + D / L ^ 2 + D / L ^ 2 + K * φ * D * (1 + ε) = M l y s + (2 * (D / L ^ 2) + K * φ * D * (1 + ε)) by ring).trans_le <|
          (ŗ ø j).trans_eq (by dsimp [D]; ring)
lemma ῰j (e : Ġ) {d B : ℝ} (E : 0 < d) (῍ : ∀ z ≥ 2, |R z * log z - d| ≤ B * ù z) :
    ∃ c₇ : ℝ, 0 ≤ c₇ ∧ ∀ (r : ℕ) (b : Bool) (y s : ℝ), 1 < y → Ϧ b ≤ s →
      s ≤ Ű y → ū b r y (y ^ (1 / s)) ≤ d * (Ļ b s / log y + c₇ * č s y * á b s / log y ^ 2) := by
  let ῐ := Δ (Û (ι _) (῍ 2 ø)) (ġ 2)
  obtain ⟨Ὲ, Ή, n⟩ := ῰f e; obtain ⟨Ὶ, Q⟩ := Ὠ
  obtain ⟨X, Z⟩ := Ν; obtain ⟨W, x⟩ := ἑ
  obtain ⟨῔, M⟩ := Ὗ e
  obtain ⟨Ῐ, H⟩ := Ŝ.1 (Ĉ.eventually (í ῔))
  obtain ⟨K, ῎, ῏⟩ := ᾫ e (fun r l y s ↦ ū l r y (y ^ (1 / s))) (fun l y s ↦ d * Ļ l s / log y)
    (fun l y s hy ↦ by have := ἖ l s; have := Č hy; positivity)
    ⟨Ὶ, fun y hy l r s _ _ _ hd ↦ Q y hy l r (y ^ (1 / s)) hd⟩
    (fun Y _ ↦ ⟨exp (ϧ Y), (Ď _).le, fun r l y s hy hyY hs _ ↦ by
      let f : ū l r y (y ^ (1 / s)) ≤ exp (ϧ (y ^ (1 / s))) := Û (ἐ _ _ _ _) <|
        (Ĭ fun k _ ↦ by have := Ž (y ^ (1 / s)); split_ifs <;> [exact ø; positivity]).trans <|
          (by rw [sum_range_succ']; linarith : _ ≤ ∑ k ∈ range (r + 1), ϧ (y ^ (1 / s)) ^ k / (Ģ k)).trans
            (Real.sum_le_exp_of_nonneg (Ž _) (r + 1))
      let ῕ : y ^ (1 / s) ≤ Y := Û (å (â hy.le Ϥ (Û (Ń l) hs)) È) hyY
      exact Û f <| ģ.2 <| đ (fun p hp ↦ by rw [ó] at hp ⊢; exact ⟨hp.1, hp.2.trans_le ῕⟩) fun _ _ _ ↦ by positivity⟩)
    ⟨2, fun y hy l s hs _ ↦ by rw [῰e]; have := Ņ (Û (Ń l) hs) y; have := ĕ l s; have := Č (Á: (1 : ℝ) < y); positivity⟩
    ⟨max (max X W) Ῐ, d * Ὲ + 6 * B, by positivity, fun y hy r l s hs hsξ ↦ by
      obtain ⟨-, hξ32, -, g⟩ := Z y (Û (ē X W) (Û (ē _ _) hy))
      obtain ⟨ῗ, c, j, A, -, hℓ1, -, D, -, ῒ, -, ῑ⟩ := x y (Û (ð X W) (Û (ē _ _) hy))
      let Ὴ := H y (Û (ð _ _) hy)
      set L := log y; set ξ := Ű y; set w := y ^ (1 / ξ); set m := log (log (3 * y)); set a := log m
      let hL := Č c; let N := Û (Ń l) hs; let hξ3 : 3 ≤ ξ :=À
      set S := (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p)
      refine ⟨S, Finset.Subset.rfl, ?_⟩
      let ΐ : ū l (r + 1) y w ≤ č s y * á l s / L ^ 4 := by
        let U : w ≤ y := å (â c.le Ϥ Á) È
        let Έ : ϧ w ≤ 2 * m :=Ò (M w g) (ì (Č Á) (ì Á U))
        let Ί : 2 * exp 1 * (2 * m) ≤ ξ - 2 := by nlinarith only [Η, D, j]
        let V : ū l (r + 1) y w ≤ 2 * (exp 1 * (2 * m) / (ξ - 2)) ^ (ξ - 2) := by
          let f := ὲ l (r + 1) c Á (by rwa [← one_div]) Ί; rwa [← one_div] at f
        have P : 2 * (exp 1 * (2 * m) / (ξ - 2)) ^ (ξ - 2) * L ^ 4 ≤ exp (-(ξ * log ξ) + 3 / 2 * ξ * a) := by
          let T : L ^ 4 = exp (4 * log L) := by rw [show (4 : ℝ) * log L = log (L ^ 4) by rw [ἧ]; simp, ť Ã]
          rw [ἀ Ã Á, T]
          refine (show 2 * exp (-((ξ - 2) * log (ξ - 2)) + (ξ - 2) * log (2 * m) + (ξ - 2)) * exp (4 * log L) =
            exp (log 2 + (-((ξ - 2) * log (ξ - 2)) + (ξ - 2) * log (2 * m) + (ξ - 2)) + 4 * log L) by simp [Ħ, ť ϣ]).trans_le (ģ.2 ?_)
          let t : ξ * log ξ - (ξ - 2) * log (ξ - 2) ≤ 2 * log ξ + 2 := by
            have := é (ϥ (Á: 0 < ξ) (Á: 0 < ξ - 2))
            rw [Ť Á Á] at this
            let f := Ø this (Á: 0 ≤ ξ - 2)
            have : ξ - 2 ≠ 0 :=À
            rw [show (ξ - 2) * (ξ / (ξ - 2) - 1) = 2 by field_simp; ring] at f; exact Á
          let Ῑ : log 2 ≤ 1 :=Ñ (é ϣ)
          let G : log (2 * m) ≤ 1 + a := by rw [ś ϣ.ne' Á]; exact Á
          let f : (ξ - 2) * log (2 * m) ≤ ξ + ξ * a :=
            (Û (Ú (Á: ξ - 2 ≤ ξ) (Ė Á)) (Ø G Á)).trans_eq Ä
          let u : 3 * ξ ≤ 1 / 2 * ξ * a :=Â
          exact Á
        rw [ÿ Ã]
        exact Û (Ú V Ã) (Û P (ῑ l s hs hsξ))
      let v := â c.le Á hsξ
      have q : (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ ¬ w ≤ p) = Þ l y w := by
        ext p; simp only [ë, Ĳ, ó, not_le]
        exact ⟨fun ⟨⟨⟨f, _⟩, u⟩, h3⟩ ↦ ⟨⟨f, h3⟩, u⟩, fun ⟨⟨f, h3⟩, u⟩ ↦ ⟨⟨⟨f, h3.trans_le v⟩, u⟩, h3⟩⟩
      let ῖ : ū l (r + 1) y (y ^ (1 / s)) ≤ ū l (r + 1) y w + ∑ p ∈ S, ū (!l) r (y / p) p / p + ᾪ l y (y ^ (1 / s)) := by
        rw [Ὦ, Ὦ l r y w, ← Ũ (Þ l y (y ^ (1 / s))) (fun p ↦ w ≤ p), q]
        linarith only [῰b l y w]
      let ῌ : ∑ p ∈ S, ū (!l) r (y / p) p / p =
          d * (∑ p ∈ S, Ļ (!l) (L / log p - 1) / (p * log (y / p))) +
          ∑ p ∈ S, (ū (!l) r (y / p) ((y / p) ^ (1 / (L / log p - 1))) - d * Ļ (!l) (L / log p - 1) / log (y / p)) / p := by
        rw [mul_sum, ← ί]; refine ď rfl fun p hp ↦ ?_
        let o := (ë.1 hp).1
        let J := (Ü (à o)).one_lt
        let C := Ş c N o
        rw [ὡ J C]; exact Å
      have F : d * (∑ p ∈ S, Ļ (!l) (L / log p - 1) / (p * log (y / p))) + ᾪ l y (y ^ (1 / s)) ≤
          d * Ļ l s / L + (d * Ὲ + 6 * B) * s ^ 2 * á l s * ù w / L := by
        refine å (ŗ (Ø (n l y s c hs hsξ hξ3 g) E.le) (῰g ῍ c hs hsξ hξ3 g)) ?_
        cases l <;> simp only [ἂ, ite_false, ᾰ, ὓ] <;> ring
      linarith⟩
  exact ⟨K / d, by positivity, fun r l y s hy hs hsξ ↦ å (῏ r l y s hy hs hsξ) Å⟩
end
section
open Real Filter Topology Finset
lemma έ (S : Ġ) : ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ (c : Bool) (s : ℝ),
    Ϧ c ≤ s → s ≤ Ű y → 1 + (#(ç c y (y ^ (1 / (Ű y - 1)))) : ℝ) ≤
      č s y * á c s * y / log y ^ 4 := by
  obtain ⟨Ῑ, ῔⟩ := ἑ; obtain ⟨῜, V⟩ := Ὗ S
  obtain ⟨ῡ, ῎⟩ := Ŝ.1 (Ĉ.eventually (í ῜))
  refine ⟨max Ῑ ῡ, fun y hy c s hs hsξ ↦ ?_⟩
  obtain ⟨῝, x, e, C, hμ100, hℓ1, -, J, ῍, Y, Ὴ, Ὶ⟩ := ῔ y ((ē _ _).trans hy)
  let ῗ := ῎ y ((ð _ _).trans hy)
  set L := log y; set m := log (log (3 * y)); set ξ := Ű y; set a := log m; set w := y ^ (1 / (ξ - 1))
  let o := Č x; let k := ň x; let hξ0 : 0 < ξ := ϥ o (İ k _)
  let ῠ : 2 ≤ w := Ὴ.trans (â x.le Á Á)
  let P : ϧ w ≤ 2 * m := by
    let ῒ : w ≤ y := (Ϣ x.le ((ϴ Á).2 Á)).trans_eq (rpow_one y)
    linarith [V w ῠ, ì (Č Á) (ì Á ῒ)]
  let ῖ : (#(ç c y w) : ℝ) ≤ exp (L + 2 * ξ - L / m) + 2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ) := by
    set u := ξ * (1 - 2 / m); set K := ⌊u⌋₊
    let hv : 1 / 2 ≤ 1 - 2 / m :=Ñ ((ü k).2 (Á: (2 : ℝ) ≤ 1 / 2 * m))
    let ῏ : ξ / 2 ≤ u :=Â
    let Xξ : u ≤ ξ := ὴ hξ0.le (sub_le_self _ Ã)
    let z : 0 < u :=Á
    let H := ᾼ z.le; let ῕ := Ἦ u
    rw [← card_filter_add_card_filter_not (fun d ↦ #d.primeFactors ≤ K)]; push_cast; gcongr
    · set D := (ç c y w).filter fun d ↦ #d.primeFactors ≤ K
      let hπ : (#(Ý w) : ℝ) ≤ 2 * w := by
        let ῐ : #(Ý w) ≤ ⌈w⌉₊ := (card_filter_le (range ⌈w⌉₊) Nat.Prime).trans (card_range _).le
        exact Ñ ((Nat.cast_le.2 ῐ).trans (Nat.ceil_lt_add_one (Á: 0 ≤ w)).le)
      let Z : (#D : ℝ) ≤ (K + 1) * (2 * w) ^ K := by
        rw [card_eq_sum_card_fiberwise (f := fun d ↦ #d.primeFactors) (t := range (K + 1)) (fun d hd ↦ by simp only [coe_filter, ᾠ, D] at hd; simpa [ἷ] using hd.2)]
        push_cast; refine (Ĭ (g := fun _ ↦ (2 * w) ^ K) fun l hl ↦ ?_).trans È
        let A : #(D.filter fun d ↦ #d.primeFactors = l) ≤ #((Ý w).powersetCard l) :=
          card_le_card_of_injOn Nat.primeFactors
            (fun d hd ↦ mem_powersetCard.2 ⟨õ (ë.1 (ë.1 hd).1).1, (ë.1 hd).2⟩)
            fun a ha b hb h ↦ by rw [← Ċ (ċ (ë.1 (ë.1 ha).1).1), ← Ċ (ċ (ë.1 (ë.1 hb).1).1), h]
        rw [card_powersetCard] at A
        exact (Nat.cast_le.2 (A.trans (Nat.choose_le_pow _ l))).trans <| by
          push_cast; exact (Ľ (ĺ _) hπ l).trans (῀ Á (ἷ.1 (mem_range.1 hl)))
      let U : (2 : ℝ) ^ u ≤ exp ξ := by rw [ũ ϣ, ģ]; nlinarith only [é ϣ, z, Xξ]
      let W : w ^ u ≤ exp (L - L / m) := by
        let N : u / (ξ - 1) ≤ 1 - 1 / m := by
          rw [ü Á]
          let ῐ : 1 ≤ ξ / m := (ÿ k).2 Á
          let ΐ : 0 ≤ 1 / m :=Ã
          linarith only [ῐ, ΐ, show u = ξ - 2 * (ξ / m) by simp only [u]; ring, show (1 - 1 / m) * (ξ - 1) = ξ - ξ / m - 1 + 1 / m by ring]
        rw [show w = y ^ (1 / (ξ - 1)) from rfl, ← rpow_mul Á, ũ Á, ģ]
        exact (show log y * (1 / (ξ - 1) * u) = L * (u / (ξ - 1)) by ring).trans_le <| (Ø N o.le).trans_eq Ä
      let Ή : (2 * w) ^ K ≤ exp ξ * exp (L - L / m) := by
        rw [← Ἴ]; exact (Ϣ Á H).trans <|
          (mul_rpow ϣ.le (Á: 0 ≤ w)).symm ▸ ķ U W Ã (Ď _).le
      exact Z.trans <| (ķ (by linarith only [H, Xξ, œ ξ] : (K : ℝ) + 1 ≤ exp ξ) Ή Ã (Ď _).le).trans_eq (by rw [← Ħ, ← Ħ]; congr 1; ring)
    · rw [Ά (p := fun d : ℕ ↦ ¬ #d.primeFactors ≤ K) (q := fun d : ℕ ↦ K + 1 ≤ #d.primeFactors) fun _ _ ↦ by omega]
      let Ῐ : 1 ≤ K := (Nat.one_le_floor_iff u).2 Á
      refine (ὠ Á (by split_ifs <;> omega) z (Ð (῕)) P (by nlinarith only [Η, ῏, J, k])).trans ?_
      rw [ἀ Ã z, show y = exp L from (ť Á).symm, Ζ, ← Ħ]
      refine Ø (ģ.2 ?_) Ç
      let v : 0 < 1 - 2 / m :=Á
      let ῌ : -1 ≤ (1 - 2 / m) * log (1 - 2 / m) := by simpa [mul_neg, mul_inv_cancel₀ v.ne'] using Ø (neg_inv_le_log v.le) v.le
      let B : 2 / m * log ξ ≤ 2 := by rw [Ŏ, ü k]; exact Á
      let G : ξ * log ξ - 3 * ξ ≤ u * log u := by
        rw [show u * log u = ξ * (1 - 2 / m) * (log ξ + log (1 - 2 / m)) by simp only [u, ś hξ0.ne' v.ne']]
        nlinarith only [B, ῌ, hξ0, show ξ * (1 - 2 / m) * (log ξ + log (1 - 2 / m)) = ξ * log ξ - ξ * (2 / m * log ξ) + ξ * ((1 - 2 / m) * log (1 - 2 / m)) by ring]
      let Ὲ : log (2 * m) ≤ 1 + a := by rw [ś ϣ.ne' k.ne']; exact Ñ (é ϣ)
      let ῞ : 0 ≤ log (2 * m) := Ė Á
      nlinarith only [G, Ὲ, ῞, Xξ, hξ0]
  let Έ : 4 * (ξ * m ^ 2) ≤ L := by
    let hξm : ξ = L / (m ^ 2 * m ^ (1 / 5 : ℝ)) := by
      dsimp only [ξ, Ű, L]; rw [show log (log (3 * y)) = m from rfl, ← Ἴ, ← rpow_add k]; norm_num; rfl
    rw [hξm, Ŏ, ἒ, ü Ã]; nlinarith only [hμ100, þ o.le (ἕ m)]
  let E : L ^ 4 = exp (4 * log L) := by rw [show (4 : ℝ) * log L = log (L ^ 4) by rw [ἧ]; norm_num, ť Ã]
  set T := L - ξ * log ξ + 3 / 2 * ξ * a with j
  let M : ξ * log ξ + 2 * ξ ≤ L / (2 * m) := (ÿ Ã).2 <| by
    let ΐξ : ξ * log ξ + 2 * ξ ≤ 2 * (ξ * m) := by nlinarith only [Ø Y hξ0.le, hξ0, e]
    nlinarith only [ΐξ, e, Έ]
  let Q : 9 + 4 * m ≤ L / (2 * m) := (ÿ Ã).2 (by nlinarith only [῍, e])
  let n : L / m = 2 * (L / (2 * m)) :=Å
  let R : L / m ≤ L := Ἠ o.le Á
  let ῑ : log 2 ≤ 1 :=Ñ (é ϣ)
  let F : log 3 ≤ 2 :=Ñ (é (Ç: (0 : ℝ) < 3))
  let hξa : 0 ≤ 3 / 2 * ξ * a :=Ã
  let ῟ : L ^ 4 ≤ exp (T - log 3) := by rw [E, ģ]; linarith only [j, M, Q, n, R, hℓ1, F, hξ0, hξa]
  let Ί : L ^ 4 * exp (L + 2 * ξ - L / m) ≤ exp (T - log 3) := by rw [E, ← Ħ, ģ]; linarith only [j, M, Q, n, hℓ1, F, hξa]
  let ῢ : L ^ 4 * (2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ)) ≤ exp (T - log 3) := by
    rw [E, mul_left_comm, ← Ħ, ← ť ϣ, ← Ħ, ģ]
    have : 6 * ξ ≤ 1 / 2 * ξ * a := by nlinarith only [C, hξ0]
    linarith only [j, this, J, hℓ1, F, ῑ, e]
  let r : L ^ 4 * (1 + exp (L + 2 * ξ - L / m) + 2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ)) ≤ y * exp (-(ξ * log ξ) + 3 / 2 * ξ * a) := by
    rw [show y * exp (-(ξ * log ξ) + 3 / 2 * ξ * a) = 3 * exp (T - log 3) by
      rw [exp_sub, ť Ç, j, show y = exp L from (ť Á).symm, ← Ħ]; field_simp; congr 1; ring]
    linarith only [῟, Ί, ῢ, show L ^ 4 * (1 + exp (L + 2 * ξ - L / m) + 2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ)) =
      L ^ 4 + L ^ 4 * exp (L + 2 * ξ - L / m) + L ^ 4 * (2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ)) by ring]
  rw [ÿ Ã, Ϩ]
  exact (Ø Á Ã).trans <| r.trans <| (Ø (Ὶ c s hs hsξ) Á).trans_eq Ä
lemma Ᾰ (n : Ġ) : ∃ c₇ : ℝ, 1 ≤ c₇ ∧ ∀ (r : ℕ) (c : Bool) (y s : ℝ),
    1 < y → Ϧ c ≤ s → s ≤ Ű y →
    (#{d ∈ ç c y (y ^ (1 / s)) | #d.primeFactors ≤ r} : ℝ) ≤
      c₇ * č s y * á c s * y / log y ^ 2 := by
  obtain ⟨t, e⟩ := έ n
  obtain ⟨E, k⟩ := ϡ
  obtain ⟨v, z⟩ := Ν
  obtain ⟨K, x, D⟩ := ᾫ n
    (fun r l y s ↦ (#{d ∈ ç l y (y ^ (1 / s)) | #d.primeFactors ≤ r} : ℝ) / y) (fun _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ ø)
    ⟨E, fun y hy l r s _ _ _ hd ↦ by rw [k y hy l r (y ^ (1 / s)) hd]⟩
    (fun Y _ ↦ ⟨(2 : ℝ) ^ #(Ý Y), by positivity, fun r l y s hy hyY hs _ ↦ Û (Ἠ (ĺ _) hy.le) <| by
      let F : y ^ (1 / s) ≤ Y := Û (å (â hy.le Ϥ (Û (Ń l) hs)) È) hyY
      let m : #(ç l y (y ^ (1 / s))) ≤ #(ļ (Ý Y)) :=
        card_le_card_of_injOn Nat.primeFactors
          (fun d hd ↦ mem_powerset.2 fun p hp ↦ by have := ó.1 (õ hd hp); exact ó.2 ⟨this.1, this.2.trans_le F⟩)
          fun a ha b hb h ↦ by rw [← Ċ (ċ ha), ← Ċ (ċ hb), h]
      rw [card_powerset] at m
      exact_mod_cast (card_filter_le _ _).trans m⟩)
    ⟨max t 3, fun y hy l s hs hsξ ↦ by
      let o : (1 : ℝ) < y :=Ñ (ð t 3)
      rw [ἠ, Ἵ, ü Á]
      linarith [e y (Û (ē _ _) hy) l s hs hsξ, ĺ (α := ℝ) #(ç l y (y ^ (1 / (Ű y - 1)))),
        show č s y * á l s / log y ^ 4 * y = č s y * á l s * y / log y ^ 4 by ring]⟩
    ⟨max (max t v) 3, 0, ø, fun y hy r l s hs hsξ ↦ by
      let o : (1 : ℝ) < y :=Ñ (ð (max t v) 3)
      obtain ⟨-, hξ32, -, -⟩ := z y (Û (ð t v) (Û (ē _ _) hy))
      let hξ1 : 1 < Ű y :=Ñ (Ω hξ32)
      set w := y ^ (1 / (Ű y - 1))
      refine ⟨(Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p), fun p hp ↦ ?_, ?_⟩
      · obtain ⟨g, C⟩ := ë.1 hp
        exact ë.2 ⟨g, Û (â o.le Á Á) C⟩
      · let j : (#{d ∈ ç l y (y ^ (1 / s)) | #d.primeFactors ≤ r + 1} : ℝ) ≤
            #(ç l y w) + ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p),
              (#{d ∈ ç (!l) (y / p) p | #d.primeFactors ≤ r} : ℝ) := by
          rw [ϊ, ← Ũ (Þ l y (y ^ (1 / s))) (fun p ↦ (p : ℝ) < w)]
          push_cast
          have u : (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ (p : ℝ) < w) ⊆ Þ l y w := fun p hp ↦ by
            rw [ë, Ĳ, ó] at hp; rw [Ĳ, ó]; exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
          have h1 : (1 : ℝ) + ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ (p : ℝ) < w),
              (#((ç (!l) (y / p) p).filter fun d ↦ #d.primeFactors ≤ r) : ℝ) ≤ #(ç l y w) := by
            refine Û (ŗ ø (đ u fun _ _ _ ↦ ĺ _)) ?_
            rw [show (1 : ℝ) + ∑ p ∈ Þ l y w, _ = (#((ç l y w).filter fun d ↦ #d.primeFactors ≤ r + 1) : ℝ) by
              rw [ϊ, Nat.cast_add, Ἵ, Nat.cast_sum]]
            exact Ð (card_filter_le _ _)
          rw [Ά (p := fun p : ℕ ↦ ¬ (p : ℝ) < w) (q := fun p : ℕ ↦ w ≤ p) fun _ _ ↦ ᾭ]; exact Á
        let G : (#(ç l y w) : ℝ) / y ≤ č s y * á l s / log y ^ 4 := by
          rw [ü Á]
          linarith [e y (Û (ē t v) (Û (ē _ _) hy)) l s hs hsξ,
            show č s y * á l s / log y ^ 4 * y = č s y * á l s * y / log y ^ 4 by ring]
        have f : (∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p),
              (#{d ∈ ç (!l) (y / p) p | #d.primeFactors ≤ r} : ℝ)) / y =
            ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p),
              (#{d ∈ ç (!l) (y / p) ((y / p) ^ (1 / (log y / log p - 1))) | #d.primeFactors ≤ r} : ℝ) / (y / p) / p := by
          rw [ᾤ]; refine ď rfl fun p hp ↦ ?_
          let g := (ë.1 hp).1
          let B := (Ü (à g)).one_lt
          let A := Ş o (Û (Ń l) hs) g
          rw [ὡ B A, div_div, ἶ _ Ã]
        simp only [zero_add, zero_mul, ᾬ, ᾱ, ὓ]
        exact Û (ß j Á) <| by rw [add_div, f]; linarith⟩
  refine ⟨K, x, fun r l y s hy hs hsξ ↦ ?_⟩
  let h := D r l y s hy hs hsξ; rw [zero_add, ü Á] at h
  exact h.trans_eq Ä
end
section
open Real Filter Finset
set_option maxHeartbeats 400000 in
lemma ῰r (c : Ġ) :
    ∃ C : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, (ϙ p)) → 2 ≤ S.card →
      ∀ (x : ℤ) (m : ℕ), (∀ k < m, ∃ p ∈ S, (p : ℤ) ∣ x + k) →
        (m : ℝ) ≤ C * ((S.card : ℝ) * log S.card) ^ 2 := by
  obtain ⟨a, t, b, ῔⟩ := ῰l c
  have ῠ := Δ ((ι _).trans (῔ 2 ø)) (ġ 2)
  obtain ⟨ῖ, hc₄, h4⟩ := ῰j c t ῔
  obtain ⟨΅, hc₅, h5⟩ := Ᾰ c
  obtain ⟨Z, ῗ⟩ := ᾵ c
  set D := (1 + 9 * log 3 ^ 5) ^ (15 : ℝ) with hD; set B := 2 * ῖ * D with hB; set A := B + 5 with ῦ; set ῕ := exp A with J
  have hD0 : 0 ≤ D :=Ã
  have M : 0 ≤ B :=Ã
  have ῐ : 0 < ῕ := Ď A
  clear_value D B A ῕
  have Ὶ : Tendsto (fun z ↦ b * (ù z * log z)) atTop (nhds (b * 0)) := by
    refine Tendsto.const_mul b <| Tendsto.congr' ?_ <| by
      simpa [ᾬ] using ((ᾘ 2).comp ((tendsto_sqrt_atTop.comp Ī).const_mul_atTop ΢κ_pos)).div_const (΢κ ^ 2)
    filter_upwards [í (1 : ℝ)] with z ῢ
    simp only [ù]; rw [mul_pow, sq_sqrt (Ė ῢ), Ἶ]; field_simp [΢κ_pos.ne']
  obtain ⟨ῑ, Ῡ⟩ := Ŝ.1 <| (Ī.eventually_ge_atTop (2 * A)).and <| (í (2 : ℝ)).and <|
    (Ὶ.eventually (ᾳ (Á: b * 0 < a / 2))).and <| (ᾗ.comp ((tendsto_pow_atTop ὏).const_mul_atTop ῐ)).eventually_ge_atTop 3
  have G : ∀ n : ℕ, #(Ý ((Nat.nth Nat.Prime n : ℝ) + 1)) = n + 1 := fun n ↦ by
    rw [Ý, show (Nat.nth Nat.Prime n : ℝ) + 1 = ((Nat.nth Nat.Prime n + 1 : ℕ) : ℝ) by push_cast; ring, Ὡ,
      Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting', Nat.count_succ_eq_succ_count (Nat.prime_nth_prime n), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  set K := 2 * ΅ * D * ῕; set v : ℕ := ⌈ῑ⌉₊ + 2; set E : ℝ := v * (log v / log 2 + 1)
  refine ⟨2 * K / a * (|Z| * E + 1) ^ 2, fun S hS hr x m hm ↦ ?_⟩
  set r := #S; set N := v * r
  have Ί : r ≤ N := Nat.le_mul_of_pos_left r Æ
  have Έ : 2 ≤ N := Û hr Ί
  obtain ⟨T, Ὲ, hT⟩ := exists_subset_card_eq (Û (Nat.sub_le_sub_right (show N ≤ #(Ý ((Nat.nth Nat.Prime N : ℝ) + 1)) by rw [G]; omega) #S) (le_card_sdiff S _))
  set ῒ := S ∪ T
  have ΐ : ∀ p ∈ ῒ, (ϙ p) := fun p hp ↦ (mem_union.1 hp).elim (hS p) fun h ↦ Ü (sdiff_subset (Ὲ h))
  have j : #ῒ = N := by rw [card_union_of_disjoint (disjoint_of_subset_right Ὲ disjoint_sdiff), hT]; omega
  set p := Nat.nth Nat.Prime (N - 1); set z : ℝ := p + 1
  have f : #(Ý z) = N :=À
  have ῢ : ῑ ≤ z := by
    have := Nat.add_two_le_nth_prime (N - 1); have : v ≤ N := Nat.le_mul_of_pos_right _ Æ
    have : (⌈ῑ⌉₊ : ℝ) + 1 ≤ p :=Ð ((Æ: ⌈ῑ⌉₊ + 1 ≤ p))
    exact Ñ (ϟ ῑ)
  obtain ⟨Ῑ, Q, H, hxi⟩ := Ῡ z ῢ
  set ℓ := log z with hℓe; set y := ῕ * z ^ 2 with U; set s := log y / ℓ with ΰ
  have ῭ : 3 ≤ Ű y :=À
  have Ῠ : 0 < A :=À
  have hℓ0 : 0 < ℓ :=À
  have hL : log y = A + 2 * ℓ := by rw [U, ś ῐ.ne' Ã, ἧ, J, log_exp]; exact É
  have hL0 : 0 < log y :=À
  have hsℓ : s * ℓ = log y := ἶ _ hℓ0.ne'
  have o : 2 ≤ s := (ÿ hℓ0).2 Á
  have L : s ≤ 5 / 2 := (ü hℓ0).2 Á
  have ῏ : y ^ (1 / s) = z := by rw [ũ Ã, show log y * (1 / s) = ℓ by rw [ΰ]; field_simp, ť Á]
  have Ὴ : 1 < y := by rw [U]; exact Ó (J ▸ one_le_exp Ῠ.le)
  have hδ : č s y ≤ D := by
    rw [č, hD]
    have hls := Ė (Á: (1 : ℝ) ≤ s); have hl3 := Ė (Ç: (1 : ℝ) ≤ 3)
    have W : s ^ 2 * log s ^ 5 / log y ^ 2 ≤ 9 * log 3 ^ 5 := by
      have : log s ≤ log 3 := ì Á Á
      have h9 : s ^ 2 * log s ^ 5 ≤ 9 * log 3 ^ 5 := ķ (by nlinarith only [o, L]) Ë Ã Ç
      have : (1 : ℝ) ≤ log y ^ 2 := by nlinarith only [hL, ῦ, M, hℓ0]
      rw [ü Ã]; nlinarith only [h9, this, show 0 ≤ log 3 ^ 5 by positivity]
    exact Û (Ὧ Ã Á Á) (Ϣ (Ñ (show 0 ≤ 9 * log 3 ^ 5 by positivity)) Á)
  clear_value s y ℓ
  have Ῐ : R z - Ğ true y z ≤ R z * (1 - 1 / ℓ) := by
    have ῌ := h4 (#(Ý z) + 1) true y s Ὴ (by simpa [Ϧ] using o) Á
    rw [῏, (ὤ (z := z) Æ y).1] at ῌ
    have hf : Ĥ s ≤ s - 3 * log (s - 1) := by
      have := Ὂ s ⟨o, by linarith⟩; rw [ge_iff_le, ü Á, sub_mul, ἶ _ Á] at this; exact Á
    have Ὺ : 2 * A / (3 * ℓ) ≤ log (s - 1) := by
      set u := A / ℓ; have ῜ : 0 ≤ u :=Ã
      have hu : u ≤ 1 / 2 := (ü hℓ0).2 Á
      have W : u / (1 + u) ≤ log (1 + u) := by
        have := é (show 0 < (1 + u)⁻¹ by positivity); rw [log_inv] at this
        have : (1 + u)⁻¹ - 1 = -(u / (1 + u)) :=À
        exact Á
      exact ö (show 2 * A / (3 * ℓ) = u / (3 / 2) by simp only [u]; ring) <|
        (Ε ῜ Á Á).trans ((À:1 + u = s - 1) ▸ W)
    have Ῥ : ῖ * č s y * á true s ≤ B := by
      have := Ņ (Á: (1 : ℝ) ≤ s) y; have := Ἤ true s; have := (ĕ true s).le
      exact å (Ë: _ ≤ ῖ * D * 2) (by rw [hB]; ring)
    have ῍ : R z - Ğ true y z ≤ a / ℓ - 4 * a / ℓ ^ 2 := by
      have W : Ļ true s / log y + ῖ * č s y * á true s / log y ^ 2 ≤ (s - 2 * A / ℓ) / (s * ℓ) + B / (s * ℓ) ^ 2 := by
        rw [Ἀ, hsℓ]; gcongr; exact Ñ (show 3 * (2 * A / (3 * ℓ)) = 2 * A / ℓ by field_simp)
      have ῟ : (s - 2 * A / ℓ) / (s * ℓ) + B / (s * ℓ) ^ 2 ≤ 1 / ℓ - 4 / ℓ ^ 2 := by
        have ῧ : 4 * s ^ 2 ≤ 2 * A * s - B := by nlinarith only [ῦ, M, o, L]
        have : 4 / ℓ ^ 2 ≤ (2 * A * s - B) / (s ^ 2 * ℓ ^ 2) := (Ŋ Ã Ã).2 (by nlinarith only [ῧ, hℓ0])
        have : (s - 2 * A / ℓ) / (s * ℓ) + B / (s * ℓ) ^ 2 = 1 / ℓ - (2 * A * s - B) / (s ^ 2 * ℓ ^ 2) :=À
        exact Á
      exact Û ῌ (å (Ø (Û W ῟) t.le) Ä)
    have w : (a - b * ù z) / ℓ ≤ R z := (ü hℓ0).2 (by rw [hℓe]; linarith [(ύ.1 (῔ z Q)).1])
    have X : a / ℓ - 4 * a / ℓ ^ 2 ≤ (a - b * ù z) / ℓ * (1 - 1 / ℓ) := by
      have V : b * ù z * ℓ ≤ 3 * a := by linarith only [H, t, show b * ù z * ℓ = b * (ù z * ℓ) by ring]
      have : b * ù z / ℓ ≤ 3 * a / ℓ ^ 2 := (Ŋ hℓ0 Ã).2 (by nlinarith only [V, hℓ0])
      have : 0 ≤ b * ù z / ℓ ^ 2 := by have := (ġ z).le; exact Ã
      have : (a - b * ù z) / ℓ * (1 - 1 / ℓ) = a / ℓ - a / ℓ ^ 2 - b * ù z / ℓ + b * ù z / ℓ ^ 2 :=À
      exact Ñ (show 4 * a / ℓ ^ 2 = a / ℓ ^ 2 + 3 * a / ℓ ^ 2 by ring)
    exact Û ῍ <| Û X <| Ú w (Α.2 <| (ϴ hℓ0).2 Á)
  have F : (#(ç true y z) : ℝ) ≤ K * z ^ 2 / ℓ ^ 2 := by
    have ῎ := h5 #(Ý z) true y s Ὴ o Á
    rw [῏, filter_true_of_mem fun d hd ↦ card_le_card (õ hd)] at ῎
    have := Ņ (Á: (1 : ℝ) ≤ s) y; have := Ἤ true s; have := (ĕ true s).le
    have : ℓ ^ 2 ≤ log y ^ 2 := Ľ hℓ0.le Á 2
    exact å (Û ῎ (Ë: _ ≤ ΅ * D * 2 * y / ℓ ^ 2)) (by rw [U]; ring)
  have g := ᾴ y ΐ (j.trans f.symm) x m
  rw [filter_eq_empty_iff.2 fun k hk h ↦ let ⟨q, hq, hqk⟩ := hm k (mem_range.1 hk); h q (mem_union_left T hq) hqk, card_empty, Nat.cast_zero] at g
  have w := ῰c z; have Ύ : R z / ℓ ≤ Ğ true y z :=À
  have W : (m : ℝ) * (R z / ℓ) ≤ K * z ^ 2 / ℓ ^ 2 := by
    have ῝ : Ğ true y z ≤ (∏ q ∈ ῒ, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z) :=
      (show Ğ true y z = R z * (Ğ true y z / R z) by field_simp).trans_le (Ú (ὒ ΐ (j.trans f.symm)) (Ē ((ϥ w hℓ0).le.trans Ύ) w.le))
    have : (m : ℝ) * Ğ true y z ≤ #(ç true y z) := by
      linarith only [g, Ø ῝ (Ĝ m), show (m : ℝ) * ((∏ q ∈ ῒ, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z)) = (m * ∏ q ∈ ῒ, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z) by ring]
    exact Û (Ø Ύ (Ĝ m)) (Û this F)
  have Ή : a / 2 ≤ R z * ℓ := by
    have : b * ù z ≤ a / 2 := by nlinarith only [H, þ ῠ (ġ z).le, show 1 ≤ ℓ by linarith only [Ῑ, ῦ, M]]
    rw [hℓe]; exact Ñ ((ύ.1 (῔ z Q)).1)
  have ῥ : (m : ℝ) ≤ 2 * K / a * z ^ 2 := by
    have : (m : ℝ) * (a / 2) ≤ K * z ^ 2 := by
      linarith only [Ú W (ἕ ℓ), Ø Ή (Ĝ m),
        show (m : ℝ) * (R z / ℓ) * ℓ ^ 2 = m * (R z * ℓ) by grind, show K * z ^ 2 / ℓ ^ 2 * ℓ ^ 2 = K * z ^ 2 by grind]
    rw [Ŏ, ÿ t]; exact Á
  have Y : (2 : ℝ) ≤ r :=Ð (hr)
  have l : log 2 ≤ log r := ì Ç Y
  have ῡ : (1 : ℝ) ≤ v :=Ð ((Æ: 1 ≤ v))
  have P : log N ≤ (log v / log 2 + 1) * log r := by
    rw [Nat.cast_mul, ś Ã Ã]
    have : log v ≤ log v / log 2 * log r := by rw [Ŏ, ÿ (Č one_lt_two)]; exact Ø l (Ė ῡ)
    linarith only [this]
  have ` : (2 : ℝ) ≤ N :=Ð (Έ)
  have ῤ : (p : ℝ) ≤ |Z| * (E * (r * log r)) := by
    have ῟ : (N : ℝ) * log N ≤ E * (r * log r) := ö (show (N : ℝ) * log N = v * r * log N by push_cast [N]; ring) <| å (Ø P (þ (ĺ _) (ĺ _))) Ä
    exact Û (ῗ N Έ) <| Û (show Z * N * log N ≤ |Z| * (N * log N) by rw [Ζ]; exact Ú (le_abs_self _) (þ (by linarith only [`]) (Ė (by linarith only [`])))) <| Ø ῟ (ι _)
  have ῞ : z ≤ (|Z| * E + 1) * (r * log r) := by nlinarith only [ῤ, Y, l, ϳ, show z = p + 1 from rfl]
  exact Û ῥ <| å (Ø (Ľ (by linarith only [Q]) ῞ 2) (Ē Ã t.le)) Ä
end
end
end Q
theorem OMA_IWANIEC_H2.sol :
  (∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
    (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) →
  ∃ C : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ≤ S.card →
    ∀ (x : ℤ) (m : ℕ), (∀ k < m, ∃ p ∈ S, (p : ℤ) ∣ x + k) →
      (m : ℝ) ≤ C * ((S.card : ℝ) * Real.log S.card) ^ 2 :=
  fun h => Q.῰r h

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R2_H1_R1.H2 :=
  OMA_IWANIEC_H2.sol
