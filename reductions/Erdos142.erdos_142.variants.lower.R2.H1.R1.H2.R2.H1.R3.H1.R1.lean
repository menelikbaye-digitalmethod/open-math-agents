import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
At a first crossing write x = n / r₃(n). Separate the quantitative
three-term density input from a purely multicolor Ramsey problem.
Suppose a coloring avoiding four-term progressions with q colors can
be converted to a three-term-progression-free cover with t colors,
where t^σ ≤ D q and σ > 1/2. The covering inequality gives x ≤ t.
Translates of a four-term extremizer supply the starting coloring of
cost q r₄(n) ≤ 3 n (1 + log n). Quantitative Roth bounds absorb the
covering loss into x^η for any η > 0, preserving an exponent above 1/2.

The finite translate-cover argument below is taken from Pixelstorm44,
Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2, commit 6a62abd9.
The Ramsey comparison is an open hypothesis. The lemmas after main prove
it with constant one on a quasipolynomial range of lengths. They also
construct a cover by splitting arbitrary color classes by binary digits.
The later lemmas also give a bound at any interval length using the common
differences of monochromatic triples through each point. Only the subset
with many such differences needs a further coloring argument.
One reduction iterates this removal. Any persistent obstruction
contains a critical subset in one original color, with disjoint triples
through every point. The set realizes many distinct common differences.
Splitting the interval in half ensures that a monochromatic triple in one
half extends at one end. Many different steps must extend a triple of
the critical set to a fourth point of the same fixed second color.
The endpoint-list lemma colors the concentrated case. Combining the two
halves of every original color reduces H2 to the dispersed half-classes.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1

open Erdos142 Real

/-- A standard quantitative Roth consequence, weaker than stretched exponential
decay. It suffices at every fixed positive exponent, however small. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
    (1 + log (n : ℝ)) * ((r 3 n : ℝ) / n) ^ η ≤ K

/-- Subquadratic comparison of multicolor van der Waerden numbers in coloring
form. The three-term cover can be recolored by choosing one set per point. -/
def H2 : Prop :=
  ∃ σ D : ℝ, 1 / 2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ,
    (∀ x ∈ Finset.Icc 1 n, f x < q) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a+i*d ∈ Finset.Icc 1 n ∧ f (a+i*d) = f a) →
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ,
      Finset.Icc 1 n ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ) ^ σ ≤ D * q

theorem popularShift : ∀ N : ℕ, 2 ≤ N → ∀ A U : Finset ℕ, A ⊆ Finset.Icc 1 N → U ⊆ Finset.Icc 1 N →
    ∃ s t : ℕ, ∃ V ⊆ U, (V.card : ℝ) ≤ (1 - (A.card : ℝ)/(2*N)) * U.card ∧
      ∀ x ∈ U, x ∉ V → ∃ y ∈ A, x+s = y+t := by
  classical
  intro N hN A U hA hU
  let P := U ×ˢ A
  let D := Finset.range (2*N)
  let diff (z : ℕ × ℕ) := z.1 + N - z.2
  let fiber (j : ℕ) := P.filter fun z => diff z = j
  have hxy {z : ℕ × ℕ} (hz : z ∈ P) :
      (1 ≤ z.1 ∧ z.1 ≤ N) ∧ 1 ≤ z.2 ∧ z.2 ≤ N :=
    ⟨Finset.mem_Icc.mp (hU (Finset.mem_product.mp hz).1),
     Finset.mem_Icc.mp (hA (Finset.mem_product.mp hz).2)⟩
  have hmap : (P : Set (ℕ × ℕ)).MapsTo diff D := by
    intro z hz
    have hh := hxy hz
    apply Finset.mem_range.mpr
    dsimp [diff]
    omega
  obtain ⟨j,hj,hmax⟩ := D.exists_max_image (fun i => (fiber i).card)
    (show D.Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have hmass : U.card*A.card ≤ (2*N)*(fiber j).card := by
    calc
      U.card*A.card = P.card := (Finset.card_product U A).symm
      _ = ∑ i ∈ D, (fiber i).card := Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _i ∈ D, (fiber j).card := Finset.sum_le_sum hmax
      _ = _ := by simp [D]
  let E := (fiber j).image Prod.fst
  have heq {z : ℕ × ℕ} (hz : z ∈ fiber j) : z.1+N = z.2+j := by
    obtain ⟨hzP,hj'⟩ := Finset.mem_filter.mp hz
    have hh := hxy hzP
    change z.1+N-z.2 = j at hj'
    omega
  have hcard : E.card = (fiber j).card := by
    apply Finset.card_image_of_injOn
    intro z hz w hw h
    apply Prod.ext h
    have h1 := heq hz
    have h2 := heq hw
    change z.1 = w.1 at h
    omega
  have hEU : E ⊆ U := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  refine ⟨N,j,U \ E,Finset.sdiff_subset,?_,?_⟩
  · have hNpos : 0 < (2*(N:ℝ)) := by exact_mod_cast (show 0 < 2*N by omega)
    have hm : (U.card:ℝ)*A.card ≤ (2*(N:ℝ))*E.card := by rw [hcard]; exact_mod_cast hmass
    have hfrac : (A.card:ℝ)/(2*N)*U.card ≤ E.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      nlinarith only [hm]
    rw [Finset.card_sdiff_of_subset hEU, Nat.cast_sub (Finset.card_mono hEU)]
    linarith
  · intro x hx hn
    have hxE : x ∈ E := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hxE
    exact ⟨z.2,(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2,heq hz⟩

/-- After m shifts, the uncovered portion decreases exponentially. -/
private theorem iterateCover {N : ℕ} (hN : 2 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (m : ℕ) :
    ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ,
      (U.card : ℝ) ≤ N * exp (-((A.card : ℝ)/(2*N)) * m) ∧
      ∀ x ∈ Finset.Icc 1 N, x ∉ U → ∃ i < m, ∃ y ∈ A, x+s i = y+t i := by
  let p : ℝ := (A.card : ℝ)/(2*N)
  change ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ, (U.card : ℝ) ≤ N * exp (-p * m) ∧ _
  induction m with
  | zero =>
    refine ⟨_, Finset.Subset.rfl, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · simp [Nat.card_Icc]
    · intro x hx hn
      exact (hn hx).elim
  | succ m ih =>
    obtain ⟨U, hU, s, t, hcount, hcovered⟩ := ih
    obtain ⟨u, v, V, hVU, hV, hnew⟩ := popularShift N hN A U hA hU
    refine ⟨V, hVU.trans hU, Function.update s m u, Function.update t m v, ?_, ?_⟩
    · calc
        (V.card : ℝ) ≤ (1-p) * U.card := hV
        _ ≤ exp (-p) * U.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [Real.add_one_le_exp (-p)]
        _ ≤ exp (-p) * (N * exp (-p * m)) :=
          mul_le_mul_of_nonneg_left hcount (exp_pos _).le
        _ = N * exp (-p * (m+1 : ℕ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
          ring
    · intro x hx hxV
      by_cases hxU : x ∈ U
      · obtain ⟨y, hy, hxy⟩ := hnew x hxU hxV
        exact ⟨m, by omega, y, hy, by simpa using hxy⟩
      · obtain ⟨i, hi, y, hy, hxy⟩ := hcovered x hx hxU
        exact ⟨i, by omega, y, hy, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using hxy⟩

/-- An extremal set supplies a cover of cost at most 3N(1+log N)/|A|. -/
private theorem cover {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (ha : 0 < A.card) :
    ∃ q : ℕ, ∃ s t : ℕ → ℕ,
      (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ i < q, ∃ y ∈ A, x+s i = y+t i := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hAr : (0:ℝ) < A.card := by exact_mod_cast ha
  have hAN : (A.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 N)
  have hlog : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let p : ℝ := A.card/(2*(N:ℝ))
  have hp : 0 < p := by dsimp [p]; positivity
  let z : ℝ := (1+log N)/p
  let q := ⌈z⌉₊
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hlo : 1+log N ≤ (q:ℝ)*p := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  have hhi : (q:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  obtain ⟨U, _, s, t, hcnt, hc⟩ := iterateCover hN hA q
  have hlt : (U.card : ℝ) < 1 := by
    calc
      (U.card : ℝ) ≤ N * exp (-p*q) := hcnt
      _ < N * exp (-log N) := by
        apply mul_lt_mul_of_pos_left _ hNr
        apply exp_lt_exp.mpr
        linarith [mul_comm (q:ℝ) p]
      _ = 1 := by rw [exp_neg, exp_log hNr]; exact mul_inv_cancel₀ hNr.ne'
  have hzero : U.card = 0 := by
    have : U.card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨q, s, t, ?_, fun x hx => hc x hx (by simp [Finset.card_eq_zero.mp hzero])⟩
  have heq : z*(A.card:ℝ) = (1+log N)*(2*N) := by dsimp [z,p]; field_simp
  have h := mul_le_mul_of_nonneg_right hhi.le hAr.le
  rw [add_mul, heq, one_mul] at h
  nlinarith [mul_nonneg hNr.le hlog]

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- The natural-number supremum defining the extremal cardinality is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩



private theorem card_le_extremal {k n : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 n) (hf : (B : Set ℕ).IsAPOfLengthFree k) : B.card ≤ r k n := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨B, hB, hf, rfl⟩
  refine ⟨n, ?_⟩
  rintro j ⟨T, hT, -, rfl⟩
  exact (Finset.card_mono hT).trans_eq (Nat.card_Icc 1 n)

private theorem colored_extremizer {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hpos : 0 < A.card) :
    ∃ (q : ℕ) (f : ℕ → ℕ), (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      (∀ x ∈ Finset.Icc 1 N, f x < q) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Finset.Icc 1 N ∧ f (a+i*d) = f a := by
  classical
  obtain ⟨q,s,t,hcost,hcover⟩ := cover hN hA hpos
  let f (x : ℕ) := if hx : x ∈ Finset.Icc 1 N then (hcover x hx).choose else 0
  have hcol x (hx : x ∈ Finset.Icc 1 N) :
      f x < q ∧ ∃ y ∈ A, x+s (f x) = y+t (f x) := by
    simpa only [f, dif_pos hx] using (hcover x hx).choose_spec
  have hproper : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a+i*d ∈ Finset.Icc 1 N ∧ f (a+i*d) = f a := by
    rintro ⟨a,d,hd,hm⟩
    have haI : a ∈ Finset.Icc 1 N := by simpa using (hm 0 (by omega)).1
    obtain ⟨b,_,hb⟩ := (hcol a haI).2
    apply no_positive_step (by omega : 1 < 4) hfree
    refine ⟨b,d,hd,?_⟩
    intro i hi
    obtain ⟨y,hy,hyEq⟩ := (hcol _ (hm i hi).1).2
    rw [(hm i hi).2] at hyEq
    have : b+i*d = y := by omega
    simpa [this] using hy

  exact ⟨q,f,hcost,fun x hx => (hcol x hx).1,hproper⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H1 := by
  classical
  intro roth ramsey
  obtain ⟨σ,D,hσ,hD,convertColors⟩ := ramsey
  let η := (σ - 1/2)/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hgap : 1/2 < σ-η := by dsimp [η]; linarith
  obtain ⟨K,hK,hlog⟩ := roth η hη
  refine ⟨σ-η, 3*D*K+1, hgap, by positivity, ?_⟩
  intro m n hn hit _
  obtain ⟨A,hA,hfree,hsize⟩ := extremizer (by decide : 1 < 4) n
  rw [← hsize]
  have hpow : 0 < (2:ℝ)^m := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h3 : 0 < r 3 n := by
    by_contra! h
    have : r 3 n = 0 := by omega
    rw [this, mul_zero] at hit
    omega
  have hprod : (2:ℝ)^m * r 3 n = n := by exact_mod_cast hit
  have hunit : (r 3 n : ℝ)/n = 1/(2:ℝ)^m := by
    rw [div_eq_div_iff hn'.ne' hpow.ne']; linarith [mul_comm ((2:ℝ)^m) (r 3 n : ℝ)]
  by_cases hN : 2 ≤ n
  · by_cases ha : A.card = 0
    · rw [ha, Nat.cast_zero]; positivity
    obtain ⟨q,f,hcost,hq,hproper⟩ := colored_extremizer hN hA hfree (Nat.pos_of_ne_zero ha)
    obtain ⟨t,B,hcover,hB,hcompare⟩ := convertColors n q hN f hq hproper
    have htotal : n ≤ t * r 3 n := calc
      n = (Finset.Icc 1 n).card := (Nat.card_Icc 1 n).symm
      _ ≤ (Finset.univ.biUnion B).card := Finset.card_mono hcover
      _ ≤ ∑ i, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, r 3 n := Finset.sum_le_sum fun i _ => card_le_extremal (hB i).1 (hB i).2
      _ = _ := by simp
    have scaled : 2^m * r 3 n ≤ t * r 3 n := hit.trans_le htotal
    have hxt : (2:ℝ)^m ≤ t := by exact_mod_cast (Nat.le_of_mul_le_mul_right scaled h3)
    have hpower := (Real.rpow_le_rpow hpow.le hxt (by linarith : 0 ≤ σ)).trans hcompare
    have hl := hlog n hN
    rw [hunit, one_div, Real.inv_rpow hpow.le, ← div_eq_mul_inv] at hl
    have hxη : 0 < ((2:ℝ)^m)^η := Real.rpow_pos_of_pos hpow _
    have hxσ : 0 < ((2:ℝ)^m)^σ := Real.rpow_pos_of_pos hpow _
    have hb : ((2:ℝ)^m)^σ * A.card ≤ (3*D*K*n) * ((2:ℝ)^m)^η := calc
      _ ≤ (D*q)*A.card := mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg _)
      _ = D*((q:ℝ)*A.card) := by ring
      _ ≤ D*(3*n*(1+log n)) := mul_le_mul_of_nonneg_left hcost hD.le
      _ ≤ D*(3*n*(K*((2:ℝ)^m)^η)) := by gcongr; exact (div_le_iff₀ hxη).mp hl
      _ = _ := by ring
    have bound : (A.card:ℝ) ≤ (3*D*K*n) * ((1:ℝ)/2^m)^(σ-η) := by
      rw [one_div, Real.inv_rpow hpow.le, Real.rpow_sub hpow, inv_div]
      rw [← mul_div_assoc, le_div_iff₀ hxσ, mul_comm (A.card:ℝ)]
      exact hb
    calc
      (A.card:ℝ) ≤ _ := bound
      _ ≤ _ := by gcongr; linarith
  · have hn1 : n=1 := by omega
    subst n
    have hm0 : m=0 := by
      by_contra! h
      have htwo : 2 ≤ 2^m := by cases m <;> simp_all [pow_succ]
      nlinarith
    subst m
    have hs := (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 1)
    have hs' : (A.card:ℝ) ≤ 1 := by exact_mod_cast hs
    simp only [pow_zero, div_one, Real.one_rpow, Nat.cast_one, mul_one]
    nlinarith [mul_pos hD hK]


open Finset

private theorem free_of_three {A : Finset ℕ} (h : ThreeAPFree (A : Set ℕ)) :
    (A : Set ℕ).IsAPOfLengthFree 3 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,mem⟩
  have h₀ : a ∈ A := by simpa using mem 0 (by decide)
  have h₁ : a+d ∈ A := by simpa using mem 1 (by decide)
  have h₂ := mem 2 (by decide)
  have := h h₀ h₁ h₂ (by omega)
  omega

/-- An explicit palette. Each base-(2b-1) digit is split into a high bit and
a remainder below b. The high bits and the squared norm of the remainders
determine a translated progression-free sphere. -/
theorem sphere_cover (k b n : ℕ) (hb : 2 ≤ b) (hn : n ≤ (2*b-1)^k) :
    ∃ B : Fin (2^k * (k*(b-1)^2 + 1)) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let R := 2*b-1
  let Colors := (Fin k → Fin 2) × Fin (k*(b-1)^2+1)
  let offset (u : Fin k → Fin 2) := 1 + Behrend.map R (fun i => (u i : ℕ)*b)
  let shell (w : ℕ) := (Behrend.sphere k b w).image (Behrend.map R)
  let cells (c : Colors) := (Icc 1 n).filter (fun x => ∃ y ∈ shell c.2, x = offset c.1 + y)
  have covers x (hx : x ∈ Icc 1 n) : ∃ c, x ∈ cells c := by
    obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hx
    let v : Fin (R^k) := ⟨x-1,by dsimp [R]; omega⟩
    let digits := finFunctionFinEquiv.symm v
    let u (i : Fin k) : Fin 2 := ⟨(digits i : ℕ)/b, by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2
      have h := (digits i).isLt
      change (digits i : ℕ) < 2*b-1 at h
      omega⟩
    let low (i : Fin k) : ℕ := digits i % b
    have lowBox : low ∈ Behrend.box k b := Behrend.mem_box.2 (fun i => Nat.mod_lt _ (by omega))
    let w := ∑ i, low i ^ 2
    let c : Colors := (u, ⟨w, Nat.lt_succ_of_le (Behrend.sum_sq_le_of_mem_box lowBox)⟩)
    refine ⟨c,mem_filter.mpr ⟨hx, Behrend.map R low, ?_, ?_⟩⟩
    · exact mem_image.mpr ⟨low,mem_filter.mpr ⟨lowBox,rfl⟩,rfl⟩
    · have repr : Behrend.map R (fun i => (digits i : ℕ)) = x-1 := by
        change (∑ i, (digits i : ℕ)*R^(i:ℕ)) = v.val
        rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
      have split : (fun i => (digits i : ℕ)) = (fun i => (u i : ℕ)*b) + low := by
        funext i
        exact (Nat.div_add_mod' _ _).symm
      rw [split, map_add] at repr
      change x = (1 + Behrend.map R (fun i => (u i : ℕ)*b)) + Behrend.map R low
      omega
  have proper (c : Colors) : ThreeAPFree ((cells c : Finset ℕ) : Set ℕ) := by
    intro x hx y hy z hz eq
    obtain ⟨x',hx',ex⟩ := (mem_filter.mp hx).2
    obtain ⟨y',hy',ey⟩ := (mem_filter.mp hy).2
    obtain ⟨z',hz',ez⟩ := (mem_filter.mp hz).2
    have H : ThreeAPFree ((shell c.2 : Finset ℕ) : Set ℕ) := Behrend.threeAPFree_image_sphere
    have := H hx' hy' hz' (by omega)
    omega
  let e := Fintype.equivFinOfCardEq (α := Colors)
    (show Fintype.card Colors = 2^k * (k*(b-1)^2+1) by simp [Colors])
  refine ⟨fun i => cells (e.symm i), ?_, fun i => ⟨filter_subset _ _,free_of_three (proper _)⟩⟩
  intro x hx
  obtain ⟨c,hc⟩ := covers x hx
  exact mem_biUnion.mpr ⟨e c,mem_univ _,by simpa using hc⟩

private theorem two_d_le_pow (d : ℕ) (hd : 0 < d) : 2*d ≤ 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d=0
    · subst d; decide
    have := ih (by omega)
    rw [pow_succ]
    omega

/-- Uniform, unconditional part of H2. The real exponent 3/5 is strictly
above 1/2, and the multiplicative constant here is one. -/
theorem short_range {d q n : ℕ} (hd : 0 < d) (hq : 2^(3*d) ≤ q)
    (hn : n ≤ 2^(2*d^2)) :
    ∃ t : ℕ, (∃ B : Fin (t) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧ (t:ℝ)^(3/5:ℝ) ≤ q := by
  let b := 2^d
  have hb : 2 ≤ b := (two_d_le_pow d hd).trans' (by omega)
  have hn' : n ≤ (2*b-1)^(2*d) := calc
    n ≤ 2^(2*d^2) := hn
    _ = b^(2*d) := by dsimp [b]; rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  let t := 2^(2*d) * ((2*d)*(b-1)^2+1)
  have hr : (2*d)*(b-1)^2+1 ≤ (2*d)*b^2 := by
    have hlt : (b-1)^2 < b^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 2*d by omega)
    omega
  have ht : t ≤ 2^(5*d) := calc
    t ≤ 2^(2*d) * ((2*d)*b^2) := Nat.mul_le_mul_left _ hr
    _ ≤ 2^(2*d) * (b*b^2) := by gcongr; exact two_d_le_pow d hd
    _ = _ := by dsimp [b]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  refine ⟨t,sphere_cover _ _ _ hb hn',?_⟩
  have ht' : (t:ℝ) ≤ (2:ℝ)^(5*d) := by exact_mod_cast ht
  calc
    (t:ℝ)^(3/5:ℝ) ≤ ((2:ℝ)^(5*d))^(3/5:ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) ht' (by norm_num)
    _ = (2:ℝ)^(3*d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
      push_cast; congr 1; ring
    _ ≤ q := by exact_mod_cast hq


/-- Splitting each original color class by successive binary digits gives a
cover. Add the child costs when a progression meets both. Otherwise the
children can share labels, so only the larger cost is needed. -/
theorem residue_tree_cover (n q : ℕ) (f : ℕ → ℕ) (bound : ∀ x ∈ Icc 1 n, f x < q)
    (depth : Fin q → ℕ) :
  let bitPart (A : Finset ℕ) (j : ℕ) (bit : Bool) :=
    A.filter (fun x => x.testBit j = bit)
  let crosses (A : Finset ℕ) (j : ℕ) := decide (∃ x : A, ∃ y : A, ∃ z : A,
    x.val+z.val = y.val+y.val ∧
    ¬ (x.val.testBit j = y.val.testBit j ∧ z.val.testBit j = y.val.testBit j))
  let treeCost : ℕ → ℕ → Finset ℕ → ℕ := Nat.rec (fun _ A => A.card)
    (fun _ child j A =>
      let l := child (j+1) (bitPart A j false)
      let r := child (j+1) (bitPart A j true)
      if crosses A j then l+r else max l r)
  ∃ B : Fin ((∑ i : Fin q, treeCost (depth i) 0 ((Icc 1 n).filter (fun x => f x = i.val)))) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  intro bitPart crosses treeCost
  classical
  let HasPalette (A : Finset ℕ) (t : ℕ) : Prop :=
    ∃ f : ℕ → ℕ, (∀ x ∈ A, f x < t) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → f x = f y → f z = f y → x = y
  have singletonPalette (A : Finset ℕ) : HasPalette A A.card := by
    classical
    let e := Fintype.equivFinOfCardEq (α := ↥A) (n := A.card) (by simp)
    let f (x : ℕ) := if hx : x ∈ A then (e ⟨x,hx⟩).val else 0
    refine ⟨f,fun x hx => by simp [f,hx],?_⟩
    intro x hx y hy z _ _ h _
    have he : e ⟨x,hx⟩ = e ⟨y,hy⟩ := Fin.ext (by simpa [f,hx,hy] using h)
    exact congrArg Subtype.val (e.injective he)
  have tree_palette (h j : ℕ) (A : Finset ℕ) : HasPalette A (treeCost h j A) := by
    induction h generalizing A j with
    | zero => exact singletonPalette A
    | succ h ih =>
      let L := bitPart A j false
      let R := bitPart A j true
      let l := treeCost h (j+1) L
      let r := treeCost h (j+1) R
      obtain ⟨fl,bl,pl⟩ := ih (j+1) L
      obtain ⟨fr,br,pr⟩ := ih (j+1) R
      let offset := if crosses A j then l else 0
      let f (x : ℕ) := if x.testBit j then offset + fr x else fl x
      have leftMem {x} (hx : x ∈ A) (e : x.testBit j = false) : x ∈ L := mem_filter.mpr ⟨hx,e⟩
      have rightMem {x} (hx : x ∈ A) (e : x.testBit j = true) : x ∈ R := mem_filter.mpr ⟨hx,e⟩
      have bound x (hx : x ∈ A) : f x < treeCost (h+1) j A := by
        change f x < (if crosses A j then l+r else max l r)
        cases e : x.testBit j with
        | false =>
          have b : fl x < l := bl _ (leftMem hx e)
          simp only [f,e,Bool.false_eq_true,if_false]
          cases crosses A j <;> simp <;> omega
        | true =>
          have b : fr x < r := br _ (rightMem hx e)
          simp only [f,e,if_true,offset]
          cases crosses A j <;> simp <;> omega
      refine ⟨f,bound,?_⟩
      intro x hx y hy z hz eq xy zy
      have sameAtCut {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (equal : f u = f v)
          (cut : crosses A j = true) : u.testBit j = v.testBit j := by
        cases eu : u.testBit j <;> cases ev : v.testBit j <;> try rfl
        · have b : fl u < l := bl _ (leftMem hu eu)
          simp [f,offset,eu,ev,cut] at equal
          omega
        · have b : fl v < l := bl _ (leftMem hv ev)
          simp [f,offset,eu,ev,cut] at equal
          omega
      have sides : x.testBit j = y.testBit j ∧ z.testBit j = y.testBit j := by
        by_contra different
        have cut : crosses A j = true := decide_eq_true
          ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,eq,different⟩
        exact different ⟨sameAtCut hx hy xy cut,sameAtCut hz hy zy cut⟩
      cases ey : y.testBit j with
      | false =>
        have ex := sides.1.trans ey
        have ez := sides.2.trans ey
        exact pl x (leftMem hx ex) y (leftMem hy ey) z (leftMem hz ez) eq
          (by simpa [f,ex,ey] using xy) (by simpa [f,ez,ey] using zy)
      | true =>
        have ex := sides.1.trans ey
        have ez := sides.2.trans ey
        exact pr x (rightMem hx ex) y (rightMem hy ey) z (rightMem hz ez) eq
          (by simpa [f,ex,ey] using xy) (by simpa [f,ez,ey] using zy)
  let paletteCost (n q : ℕ) (f : ℕ → ℕ) (depth : Fin q → ℕ) :=
    (∑ i : Fin q, treeCost (depth i) 0 ((Icc 1 n).filter (fun x => f x = i.val)))
  let A (i : Fin q) := (Icc 1 n).filter (fun x => f x = i.val)
  let size (i : Fin q) := treeCost (depth i) 0 (A i)
  choose col valid proper using (fun i : Fin q => tree_palette (depth i) 0 (A i))
  let C := (i : Fin q) × Fin (size i)
  let e := Fintype.equivFinOfCardEq (α := C) (n := paletteCost n q f depth)
    (by simp [C,size,A,paletteCost,Fintype.card_sigma])
  let cell (c : C) := (A c.1).filter (fun x => col c.1 x = c.2.val)
  refine ⟨fun i => cell (e.symm i),?_,?_⟩
  · intro x hx
    let i : Fin q := ⟨f x,bound x hx⟩
    have hi : x ∈ A i := mem_filter.mpr ⟨hx,rfl⟩
    let c : C := ⟨i,⟨col i x,valid i x hi⟩⟩
    exact mem_biUnion.mpr ⟨e c,mem_univ _,by simpa [cell,c] using
      (show x ∈ cell c from mem_filter.mpr ⟨hi,rfl⟩)⟩
  · intro i
    let c := e.symm i
    refine ⟨fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1,free_of_three ?_⟩
    intro x hx y hy z hz eq
    obtain ⟨hx',ex⟩ := mem_filter.mp (show x ∈ cell c from hx)
    obtain ⟨hy',ey⟩ := mem_filter.mp (show y ∈ cell c from hy)
    obtain ⟨hz',ez⟩ := mem_filter.mp (show z ∈ cell c from hz)
    exact proper c.1 x hx' y hy' z hz' eq (ex.trans ey.symm) (ez.trans ey.symm)


/-- The remaining coloring problem can be restricted to intervals outside
the digit range and colorings for which every tested residue tree exceeds
the stated budget. The supplied exponent may differ from 3/5. -/
theorem ramsey_of_remaining
    (hard : ∃ σ D : ℝ, 1/2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n →
      (∀ k b : ℕ, 2 ≤ b →
        ((2^k * (k*(b-1)^2+1) : ℕ) : ℝ)^(3/5:ℝ) ≤ q → (2*b-1)^k < n) →
      ∀ f : ℕ → ℕ, (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) →
      (let bitPart (A : Finset ℕ) (j : ℕ) (bit : Bool) :=
          A.filter (fun x => x.testBit j = bit)
        let crosses (A : Finset ℕ) (j : ℕ) := decide (∃ x : A, ∃ y : A, ∃ z : A,
          x.val+z.val = y.val+y.val ∧
          ¬ (x.val.testBit j = y.val.testBit j ∧ z.val.testBit j = y.val.testBit j))
        let treeCost : ℕ → ℕ → Finset ℕ → ℕ := Nat.rec (fun _ A => A.card)
          (fun _ child j A =>
            let l := child (j+1) (bitPart A j false)
            let r := child (j+1) (bitPart A j true)
            if crosses A j then l+r else max l r)
        ∀ g : ℕ → ℕ, (∀ x ∈ Icc 1 n, g x < q) → ∀ depth : Fin q → ℕ,
        (q:ℝ) < (((∑ i : Fin q, treeCost (depth i) 0 ((Icc 1 n).filter (fun x => g x = i.val))) : ℕ) : ℝ)^(3/5:ℝ)) →
      ∃ t : ℕ, (∃ B : Fin (t) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧ (t:ℝ)^σ ≤ D*q) : H2 := by
  classical
  obtain ⟨σ,D,hσ,hD,hard⟩ := hard
  refine ⟨min σ (3/5),max D 1,lt_min hσ (by norm_num),lt_max_of_lt_left hD,?_⟩
  intro n q hn f bound proper
  have finish (t : ℕ) (cov : ∃ B : Fin (t) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) {s C : ℝ} (hs : min σ (3/5) ≤ s)
      (hC : C ≤ max D 1) (price : (t:ℝ)^s ≤ C*q) :
      ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
        (∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (t:ℝ)^(min σ (3/5)) ≤ max D 1*q := by
    obtain ⟨B,hB,good⟩ := cov
    obtain ⟨i,_,_⟩ := mem_biUnion.mp (hB (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Icc 1 n))
    have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by have := i.isLt; omega)
    exact ⟨t,B,hB,good,(Real.rpow_le_rpow_of_exponent_le ht hs).trans
      (price.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg q)))⟩
  by_cases small : ∃ k b : ℕ, 2 ≤ b ∧
      ((2^k * (k*(b-1)^2+1) : ℕ) : ℝ)^(3/5:ℝ) ≤ q ∧ n ≤ (2*b-1)^k
  · obtain ⟨k,b,hb,hq,hn'⟩ := small
    exact finish _ (sphere_cover k b n hb hn') (min_le_right ..) (le_max_right ..)
      (by rw [one_mul]; exact hq)
  let bitPart (A : Finset ℕ) (j : ℕ) (bit : Bool) :=
    A.filter (fun x => x.testBit j = bit)
  let crosses (A : Finset ℕ) (j : ℕ) := decide (∃ x : A, ∃ y : A, ∃ z : A,
    x.val+z.val = y.val+y.val ∧
    ¬ (x.val.testBit j = y.val.testBit j ∧ z.val.testBit j = y.val.testBit j))
  let treeCost : ℕ → ℕ → Finset ℕ → ℕ := Nat.rec (fun _ A => A.card)
    (fun _ child j A =>
      let l := child (j+1) (bitPart A j false)
      let r := child (j+1) (bitPart A j true)
      if crosses A j then l+r else max l r)
  
  let cost (g : ℕ → ℕ) (depth : Fin q → ℕ) := (∑ i : Fin q, treeCost (depth i) 0 ((Icc 1 n).filter (fun x => g x = i.val)))
  by_cases cheap : ∃ g : ℕ → ℕ, (∀ x ∈ Icc 1 n, g x < q) ∧
      ∃ depth : Fin q → ℕ, (cost g depth : ℝ)^(3/5:ℝ) ≤ q
  · obtain ⟨g,hg,depth,hd⟩ := cheap
    exact finish (cost g depth) (residue_tree_cover n q g hg depth)
      (min_le_right ..) (le_max_right ..) (by rw [one_mul]; exact hd)
  have long k b (hb : 2 ≤ b) (hq : ((2^k * (k*(b-1)^2+1) : ℕ) : ℝ)^(3/5:ℝ) ≤ q) :
      (2*b-1)^k < n := lt_of_not_ge (fun h => small ⟨k,b,hb,hq,h⟩)
  obtain ⟨t,cov,ht⟩ := hard n q hn long f bound proper
    (fun g hg depth => lt_of_not_ge fun h => cheap ⟨g,hg,depth,h⟩)
  exact finish t cov (min_le_left ..) (le_max_left ..) ht

/-- The three-uniform case of the Wanless–Wood elementary counting bound
(arXiv:2008.00775, Theorem 2).
For each lost coloring, forget two equal colors on a monochromatic edge.
The third color determines both forgotten colors. -/
theorem color_triples {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (k : ℕ) (hk : 0 < k)
    (three : ∀ e ∈ E, e.card = 3)
    (degree : ∀ x : V, (E.filter (fun e => x ∈ e)).card ≤ k^2) :
    ∃ c : V → Fin (2*k), ∀ e ∈ E, ¬ ∃ a, ∀ v ∈ e, c v = a := by
  classical
  let C := Fin (2*k)
  let mono (e : Finset V) (c : V → C) := ∃ a, ∀ v ∈ e, c v = a
  let P (S : Finset V) := univ.filter (fun c : V → C => ∀ e ∈ E, e ⊆ S → ¬ mono e c)
  have memP {S : Finset V} {c : V → C} :
      c ∈ P S ↔ ∀ e ∈ E, e ⊆ S → ¬ mono e c := by simp [P]
  have subP {S T : Finset V} (h : T ⊆ S) : P S ⊆ P T :=
    fun _ hc => memP.mpr (fun e he heT => memP.mp hc e he (heT.trans h))
  have growth (S : Finset V) : ∀ x ∈ S, (P (S.erase x)).card ≤ 2*(P S).card := by
    induction S using Finset.strongInductionOn
    rename_i S ih
    intro x hx
    let T := S.erase x
    let I := E.filter (fun e => x ∈ e ∧ e ⊆ S)
    let bad (e : Finset V) := (P T).filter (mono e)
    have perEdge (e : Finset V) (he : e ∈ I) : (2*k^2)*(bad e).card ≤ (P T).card := by
      obtain ⟨hE,hxE,hS⟩ := mem_filter.mp he
      have hpair : (e.erase x).card = 2 := by rw [card_erase_of_mem hxE, three e hE]
      obtain ⟨y,z,hyz,hyzEq⟩ := card_eq_two.mp hpair
      have hy : y ∈ e.erase x := by rw [hyzEq]; simp
      have hz : z ∈ e.erase x := by rw [hyzEq]; simp
      obtain ⟨hyx,hye⟩ := mem_erase.mp hy
      obtain ⟨hzx,hze⟩ := mem_erase.mp hz
      have hyT : y ∈ T := mem_erase.mpr ⟨hyx,hS hye⟩
      let changeTwo (p : (V → C) × (C × C)) :=
        Function.update (Function.update p.1 x p.2.1) y p.2.2
      have unchanged (p : (V → C) × (C × C)) (v : V) (hvx : v ≠ x) (hvy : v ≠ y) :
          changeTwo p v = p.1 v := by simp [changeTwo, Function.update_of_ne, hvx, hvy]
      have maps : Set.MapsTo changeTwo ((bad e ×ˢ (univ : Finset (C × C))) : Finset _)
          (P (T.erase y)) := by
        intro p hp
        have hold := (mem_filter.mp (mem_product.mp hp).1).1
        apply memP.mpr
        intro edge hedge hsubset hm
        apply memP.mp hold edge hedge (hsubset.trans (erase_subset ..))
        obtain ⟨a,ha⟩ := hm
        refine ⟨a,fun v hv => ?_⟩
        obtain ⟨hvy,hvT⟩ := mem_erase.mp (hsubset hv)
        have hvx := (mem_erase.mp hvT).1
        rw [← unchanged p v hvx hvy]
        exact ha v hv
      have inj : Set.InjOn changeTwo ((bad e ×ˢ (univ : Finset (C × C))) : Finset _) := by
        intro p hp q hq heq
        obtain ⟨a,ha⟩ := (mem_filter.mp (mem_product.mp hp).1).2
        obtain ⟨b,hb⟩ := (mem_filter.mp (mem_product.mp hq).1).2
        have same : a = b := by
          simpa [unchanged p z hzx hyz.symm, unchanged q z hzx hyz.symm, ha z hze, hb z hze]
            using congrFun heq z
        apply Prod.ext
        · funext v
          by_cases vx : v = x
          · subst v; exact (ha x hxE).trans (same.trans (hb x hxE).symm)
          by_cases vy : v = y
          · subst v; exact (ha y hye).trans (same.trans (hb y hye).symm)
          simpa [unchanged p v vx vy, unchanged q v vx vy] using congrFun heq v
        · apply Prod.ext
          · simpa [changeTwo,Function.update_of_ne hyx.symm] using congrFun heq x
          · simpa [changeTwo] using congrFun heq y
      have count := card_le_card_of_injOn changeTwo maps inj
      have count' : (bad e).card * ((2*k)*(2*k)) ≤ (P (T.erase y)).card := by
        simpa [C] using count
      have shrink := ih T (erase_ssubset hx) y hyT
      nlinarith only [count',shrink]
    have lost : P T \ P S ⊆ I.biUnion bad := by
      intro c hc
      obtain ⟨hcT,hcS⟩ := mem_sdiff.mp hc
      have hnot := mt memP.mpr hcS
      push Not at hnot
      obtain ⟨e,he,hes,hm⟩ := hnot
      have hxe : x ∈ e := by
        by_contra h
        exact (memP.mp hcT e he (fun v hv => mem_erase.mpr
          ⟨fun hvx => h (hvx ▸ hv),hes hv⟩)) hm
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hxe,hes⟩,mem_filter.mpr ⟨hcT,hm⟩⟩
    have hi : I.card ≤ k^2 := (card_mono (show I ⊆ E.filter (fun e => x ∈ e) from
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)).trans (degree x)
    have mass : (2*k^2)*(P T \ P S).card ≤ k^2*(P T).card := calc
      _ ≤ (2*k^2) * ∑ e ∈ I, (bad e).card :=
        Nat.mul_le_mul_left _ ((card_mono lost).trans (card_biUnion_le ..))
      _ = ∑ e ∈ I, (2*k^2)*(bad e).card := Finset.mul_sum ..
      _ ≤ ∑ _e ∈ I, (P T).card := sum_le_sum perEdge
      _ = I.card * (P T).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hi
    have twoLost : 2*(P T \ P S).card ≤ (P T).card := by
      apply Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mass) (show 0 < k^2 by positivity)

    have hsub : P S ⊆ P T := subP (erase_subset ..)
    have hdiff := card_sdiff_add_card_eq_card hsub
    change (P T).card ≤ 2*(P S).card
    omega
  have pos (S : Finset V) : 0 < (P S).card := by
    induction S using Finset.induction_on with
    | empty =>
      apply card_pos.mpr
      refine ⟨fun _ => ⟨0,by omega⟩, memP.mpr ?_⟩
      intro e he hsub
      have := three e he
      simp_all
    | @insert x S hx ih =>
      have h := growth (insert x S) x (mem_insert_self ..)
      rw [erase_insert hx] at h
      omega
  obtain ⟨c,hc⟩ := card_pos.mp (pos univ)
  exact ⟨c,fun e he => memP.mp hc e he (subset_univ _)⟩

/-- Two monochromatic triples through one point with the same positive step
must coincide in any coloring with no monochromatic four-term progression. -/
private theorem starts_eq {n a b d x : ℕ} {f : ℕ → ℕ} (hd : 0 < d)
    (noFour : ¬ ∃ s r : ℕ, 0 < r ∧ ∀ i < 4,
      s+i*r ∈ Icc 1 n ∧ f (s+i*r) = f s)
    (A : ∀ i < 3, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f x)
    (B : ∀ i < 3, b+i*d ∈ Icc 1 n ∧ f (b+i*d) = f x)
    (ax : x = a ∨ x = a+d ∨ x = a+2*d)
    (bx : x = b ∨ x = b+d ∨ x = b+2*d) : a = b := by
  have exclude (u v : ℕ)
      (U : ∀ i < 3, u+i*d ∈ Icc 1 n ∧ f (u+i*d) = f x)
      (V : ∀ i < 3, v+i*d ∈ Icc 1 n ∧ f (v+i*d) = f x)
      (ux : x = u ∨ x = u+d ∨ x = u+2*d)
      (vx : x = v ∨ x = v+d ∨ x = v+2*d) : ¬ u < v := by
    intro hlt
    apply noFour
    refine ⟨u,d,hd,fun i hi => ?_⟩
    have hu : f u = f x := by simpa using (U 0 (by decide)).2
    by_cases h : i < 3
    · exact ⟨(U i h).1,(U i h).2.trans hu.symm⟩
    have h3 : i = 3 := by omega
    have hit : u+i*d = v+d ∨ u+i*d = v+2*d := by subst i; omega
    have hlast : u+i*d ∈ Icc 1 n ∧ f (u+i*d) = f x := by
      rcases hit with h | h
      · simpa [h] using V 1 (by decide)
      · simpa [h] using V 2 (by decide)
    exact ⟨hlast.1,hlast.2.trans hu.symm⟩
  exact le_antisymm (le_of_not_gt (exclude b a B A bx ax)) (le_of_not_gt (exclude a b A B ax bx))

/-- Outside any exceptional set, at most k² common differences per point
give a three-term-progression-free cover costing 2qk at any interval length. -/
private theorem cover_outside_internal (n q k : ℕ) (hk : 0 < k) (f : ℕ → ℕ)
    (bound : ∀ x ∈ Icc 1 n, f x < q)
    (noFour : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a)
    (U : Finset ℕ) (D : ℕ → Finset ℕ) (size : ∀ x ∈ Icc 1 n, x ∉ U → (D x).card ≤ k^2)
    (steps : ∀ a d : ℕ, 0 < d → 1 ≤ a → a+2*d ≤ n →
      f a = f (a+d) → f (a+d) = f (a+2*d) →
      a ∉ U → a+d ∉ U → a+2*d ∉ U → ∀ x ∈ ({a,a+d,a+2*d} : Finset ℕ), d ∈ D x) :
    ∃ B : Fin (q*(2*k)) → Finset ℕ, Icc 1 n \ U ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let V := ↥(Icc 1 n)
  let pairs := ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun p : ℕ × ℕ =>
    (p.1+2*p.2 ≤ n ∧ f p.1 = f (p.1+p.2) ∧ f (p.1+p.2) = f (p.1+2*p.2)) ∧
    (p.1 ∉ U ∧ p.1+p.2 ∉ U ∧ p.1+2*p.2 ∉ U))
  let edge (p : ℕ × ℕ) := (univ : Finset V).filter (fun v =>
    v.val = p.1 ∨ v.val = p.1+p.2 ∨ v.val = p.1+2*p.2)
  let E := pairs.image edge
  have info {a d : ℕ} (h : (a,d) ∈ pairs) :
      1 ≤ a ∧ 0 < d ∧ a+2*d ≤ n ∧ f a = f (a+d) ∧ f (a+d) = f (a+2*d) := by
    obtain ⟨hu,hs⟩ := mem_filter.mp h
    obtain ⟨ha,hd⟩ := mem_product.mp hu
    exact ⟨(mem_Icc.mp ha).1,(mem_Icc.mp hd).1,hs.1⟩
  have atEdge (p : ℕ × ℕ) (v : V) :
      v ∈ edge p ↔ v.val = p.1 ∨ v.val = p.1+p.2 ∨ v.val = p.1+2*p.2 := by simp [edge]
  have three : ∀ e ∈ E, e.card = 3 := by
    intro e he
    obtain ⟨⟨a,d⟩,hp,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hd,hn,-,-⟩ := info hp
    let u : V := ⟨a,mem_Icc.mpr ⟨ha,by omega⟩⟩
    let v : V := ⟨a+d,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    let w : V := ⟨a+2*d,mem_Icc.mpr ⟨by omega,hn⟩⟩
    apply card_eq_three.mpr
    refine ⟨u,v,w,?_,?_,?_,?_⟩
    · intro h; have : a = a+d := congrArg Subtype.val h; omega
    · intro h; have : a = a+2*d := congrArg Subtype.val h; omega
    · intro h; have : a+d = a+2*d := congrArg Subtype.val h; omega
    · ext y
      simp only [atEdge,mem_insert,mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
      · rintro (rfl | rfl | rfl) <;> simp [u,v,w]
  have degree (x : V) : (E.filter (fun e => x ∈ e)).card ≤ k^2 := by
    let I := pairs.filter (fun p => x ∈ edge p)
    have hit {a d : ℕ} (h : (a,d) ∈ I) :
        x.val = a ∨ x.val = a+d ∨ x.val = a+2*d := (atEdge _ _).mp (mem_filter.mp h).2
    have outside {a d : ℕ} (h : (a,d) ∈ I) : x.val ∉ U := by
      obtain ⟨h₀,h₁,h₂⟩ := (mem_filter.mp (mem_filter.mp h).1).2.2
      rcases hit h with t | t | t
      · simpa only [t] using h₀
      · simpa only [t] using h₁
      · simpa only [t] using h₂
    have entire {a d : ℕ} (h : (a,d) ∈ I) :
        ∀ i < 3, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f x.val := by
      obtain ⟨ha,hd,hn,h₁,h₂⟩ := info (mem_filter.mp h).1
      have hx : f a = f x.val := by rcases hit h with t | t | t <;> rw [t] <;> grind
      intro i hi
      interval_cases i <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,mem_Icc] <;> grind
    have bounds : I.card ≤ (D x.val).card := by
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨a,d⟩ h
        obtain ⟨ha,hd,hn,h₁,h₂⟩ := info (mem_filter.mp h).1
        obtain ⟨ua,ub,uc⟩ := (mem_filter.mp (mem_filter.mp h).1).2.2
        exact steps a d hd ha hn h₁ h₂ ua ub uc _ (by simpa only [mem_insert,mem_singleton] using hit h)
      · rintro ⟨a,d⟩ h ⟨b,d'⟩ h' rfl'
        change d = d' at rfl'
        subst d'
        exact Prod.ext (starts_eq (info (mem_filter.mp h).1).2.1 noFour
          (entire h) (entire h') (hit h) (hit h')) rfl
    have sub : E.filter (fun e => x ∈ e) ⊆ I.image edge := by
      intro e he
      obtain ⟨hE,hx⟩ := mem_filter.mp he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hE
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩,rfl⟩
    apply (card_mono sub).trans (card_image_le.trans ?_)
    by_cases hI : I.Nonempty
    · obtain ⟨⟨a,d⟩,hp⟩ := hI
      exact bounds.trans (size _ x.property (outside hp))
    · simp [not_nonempty_iff_eq_empty.mp hI]
  obtain ⟨c,hc⟩ := color_triples E k hk three degree
  let L := Fin q × Fin (2*k)
  let index := Fintype.equivFinOfCardEq (α := L) (n := q*(2*k)) (by simp [L])
  let label (x : V) : L := (⟨f x.val,bound _ x.property⟩,c x)
  let B (i : Fin (q*(2*k))) := ((univ : Finset V).filter
      (fun x => x.val ∉ U ∧ index (label x) = i)).image Subtype.val
  have cell {x : ℕ} {i : Fin (q*(2*k))} (h : x ∈ B i) :
      ∃ hx : x ∈ Icc 1 n, x ∉ U ∧ label ⟨x,hx⟩ = index.symm i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨v.property,(mem_filter.mp hv).2.1,index.eq_symm_apply.mpr (mem_filter.mp hv).2.2⟩
  refine ⟨B,?_,fun i => ⟨fun x hx => (cell hx).choose,?_⟩⟩
  · intro x hx
    let v : V := ⟨x,(mem_sdiff.mp hx).1⟩
    exact mem_biUnion.mpr ⟨index (label v),mem_univ _,mem_image.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2,rfl⟩,rfl⟩⟩
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,hm⟩
  have h0 : a ∈ B i := by simpa using hm 0 (by decide)
  have h1 : a+d ∈ B i := by simpa using hm 1 (by decide)
  have h2 : a+2*d ∈ B i := hm 2 (by decide)
  obtain ⟨hA,hAu,ha⟩ := cell h0
  obtain ⟨hB,hBu,hb⟩ := cell h1
  obtain ⟨hC,hCu,hw⟩ := cell h2
  have f1 : f a = f (a+d) := congrArg (fun (t : L) => t.1.val) (ha.trans hb.symm)
  have f2 : f (a+d) = f (a+2*d) := congrArg (fun (t : L) => t.1.val) (hb.trans hw.symm)
  have hp : (a,d) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hA,mem_Icc.mpr
    ⟨hd,by have := (mem_Icc.mp hC).2; omega⟩⟩,⟨(mem_Icc.mp hC).2,f1,f2⟩,hAu,hBu,hCu⟩
  apply hc (edge (a,d)) (mem_image.mpr ⟨_,hp,rfl⟩)
  refine ⟨(index.symm i).2,fun v hv => ?_⟩
  rcases (atEdge _ _).mp hv with h | h | h
  · have eq : v = ⟨a,hA⟩ := Subtype.ext h
    exact eq ▸ congrArg Prod.snd ha
  · have eq : v = ⟨a+d,hB⟩ := Subtype.ext h
    exact eq ▸ congrArg Prod.snd hb
  · have eq : v = ⟨a+2*d,hC⟩ := Subtype.ext h
    exact eq ▸ congrArg Prod.snd hw

/-- Outside any exceptional set, at most k² common differences per point
give a three-term-progression-free cover costing 2qk at any interval length. -/
theorem cover_outside_exceptions (n q k : ℕ) (hk : 0 < k) (f : ℕ → ℕ)
    (bound : ∀ x ∈ Icc 1 n, f x < q)
    (noFour : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a)
    (U : Finset ℕ) (D : ℕ → Finset ℕ) (size : ∀ x ∈ Icc 1 n, x ∉ U → (D x).card ≤ k^2)
    (steps : ∀ a d : ℕ, 0 < d → 1 ≤ a → a+2*d ≤ n →
      f a = f (a+d) → f (a+d) = f (a+2*d) → ∀ x ∈ ({a,a+d,a+2*d} : Finset ℕ), d ∈ D x) :
    ∃ B : Fin (q*(2*k)) → Finset ℕ, Icc 1 n \ U ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  exact cover_outside_internal n q k hk f bound noFour U D size
    (fun a d hd ha hn h₁ h₂ _ _ _ => steps a d hd ha hn h₁ h₂)

private theorem combine_on_set {n u v : ℕ} {S U : Finset ℕ}
    (B : Fin u → Finset ℕ) (F : Fin v → Finset ℕ)
    (bc : S \ U ⊆ univ.biUnion B) (fc : S ∩ U ⊆ univ.biUnion F)
    (bf : ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (ff : ∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ G : Fin (u+v) → Finset ℕ, S ⊆ univ.biUnion G ∧
      ∀ i, G i ⊆ Icc 1 n ∧ ((G i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let G (i : Fin (u+v)) := Sum.elim B F (finSumFinEquiv.symm i)
  refine ⟨G,fun x hx => ?_,fun i => ?_⟩
  · by_cases h : x ∈ U
    · obtain ⟨j,-,hj⟩ := mem_biUnion.mp (fc (mem_inter.mpr ⟨hx,h⟩))
      exact mem_biUnion.mpr ⟨finSumFinEquiv (Sum.inr j),mem_univ _,by simpa [G] using hj⟩
    · obtain ⟨j,-,hj⟩ := mem_biUnion.mp (bc (mem_sdiff.mpr ⟨hx,h⟩))
      exact mem_biUnion.mpr ⟨finSumFinEquiv (Sum.inl j),mem_univ _,by simpa [G] using hj⟩
  · cases h : finSumFinEquiv.symm i with
    | inl j => simpa [G,h] using bf j
    | inr j => simpa [G,h] using ff j

private theorem combine_covers {n u v : ℕ} {U : Finset ℕ}
    (B : Fin u → Finset ℕ) (F : Fin v → Finset ℕ)
    (bc : Icc 1 n \ U ⊆ univ.biUnion B) (fc : U ⊆ univ.biUnion F)
    (bf : ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (ff : ∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ G : Fin (u+v) → Finset ℕ, Icc 1 n ⊆ univ.biUnion G ∧
      ∀ i, G i ⊆ Icc 1 n ∧ ((G i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  exact combine_on_set B F bc (inter_subset_right.trans fc) bf ff

/-- Only the high-incidence points need a further coloring argument.
At each eligible k the remaining case requires that these points alone
cannot be covered by qk three-term-progression-free colors. -/
theorem ramsey_of_concentrated_steps
    (hard : ∃ σ D : ℝ, 1/2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n →
      ∀ f : ℕ → ℕ, (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) →
      (∀ k : ℕ, 0 < k → k^3 ≤ q^2 →
        let hot := (Icc 1 n).filter (fun x => k^2 <
        ((Icc 1 n).filter (fun d => ∃ a ∈ Icc 1 n, a+2*d ≤ n ∧
          f a = f (a+d) ∧ f (a+d) = f (a+2*d) ∧ x ∈ ({a,a+d,a+2*d} : Finset ℕ))).card)
        ¬ ∃ F : Fin (q*k) → Finset ℕ, hot ⊆ univ.biUnion F ∧
          ∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
      ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
        (∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (t:ℝ)^σ ≤ D*q) :
    H2 := by
  classical
  obtain ⟨σ,D,hσ,hD,hard⟩ := hard
  refine ⟨min σ (3/5),max D 3,lt_min hσ (by norm_num),lt_max_of_lt_left hD,?_⟩
  intro n q hn f bound noFour
  let diffs (x : ℕ) := (Icc 1 n).filter (fun d => ∃ a ∈ Icc 1 n, a+2*d ≤ n ∧
    f a = f (a+d) ∧ f (a+d) = f (a+2*d) ∧ x ∈ ({a,a+d,a+2*d} : Finset ℕ))
  have finish {s K : ℝ} {t : ℕ} (B : Fin t → Finset ℕ) (cov : Icc 1 n ⊆ univ.biUnion B)
      (free : ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
      (hs : min σ (3/5) ≤ s) (hK : K ≤ max D 3) (price : (t:ℝ)^s ≤ K*q) :
      ∃ u : ℕ, ∃ F : Fin u → Finset ℕ, Icc 1 n ⊆ univ.biUnion F ∧
        (∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (u:ℝ)^(min σ (3/5)) ≤ max D 3*q := by
    obtain ⟨i,-,-⟩ := mem_biUnion.mp (cov (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Icc 1 n))
    have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by have := i.isLt; omega)
    exact ⟨t,B,cov,free,(Real.rpow_le_rpow_of_exponent_le ht hs).trans
      (price.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg q)))⟩
  let hot (k : ℕ) := (Icc 1 n).filter (fun x => k^2 < (diffs x).card)
  let cheap (k : ℕ) := ∃ F : Fin (q*k) → Finset ℕ, hot k ⊆ univ.biUnion F ∧
    ∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3
  by_cases low : ∃ k : ℕ, 0 < k ∧ k^3 ≤ q^2 ∧ cheap k
  · obtain ⟨k,hk,hscale,F,hfc,hff⟩ := low
    obtain ⟨B,bc,bf⟩ := cover_outside_exceptions n q k hk f bound noFour (hot k) diffs
      (fun x hx exc => le_of_not_gt (fun h => exc (mem_filter.mpr ⟨hx,h⟩)))
      (fun a d hd ha hn' hf hg x hx => mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,by omega⟩,a,mem_Icc.mpr ⟨ha,by omega⟩,hn',hf,hg,hx⟩)
    obtain ⟨G,cov,free⟩ := combine_covers B F bc hfc bf hff
    apply finish G cov free (min_le_right ..) (le_max_right ..)
    have cube : (q*(2*k)+q*k)^3 ≤ (3*q)^5 := calc
      _ = 27*q^3*k^3 := by ring
      _ ≤ 27*q^3*q^2 := Nat.mul_le_mul_left _ hscale
      _ ≤ (3*q)^5 := by ring_nf; omega
    have rCube : ((q*(2*k)+q*k : ℕ) : ℝ)^3 ≤ (3*(q:ℝ))^5 := by exact_mod_cast cube
    have hpow : ((((q*(2*k)+q*k : ℕ) : ℝ)^(3/5:ℝ))^5) ≤ (3*(q:ℝ))^5 := by
      rw [← Real.rpow_natCast (n := 5), ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using rCube
    by_contra! h
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ h (by positivity) (by decide))
  · push Not at low
    obtain ⟨t,B,cov,free,price⟩ := hard n q hn f bound noFour low
    exact finish B cov free (min_le_left ..) (le_max_left ..) price


/-- Recompute the local progression degrees inside the surviving set at
each round. The palettes for all removed layers together cost twice q
times the sum of the thresholds' square roots. -/
theorem peeling_cover (n q : ℕ) (f : ℕ → ℕ)
    (bound : ∀ x ∈ Icc 1 n, f x < q)
    (noFour : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) :
    let diffs (S : Finset ℕ) (x : ℕ) := (Icc 1 n).filter (fun d =>
      ∃ a ∈ S, a+d ∈ S ∧ a+2*d ∈ S ∧ f a = f (a+d) ∧ f (a+d) = f (a+2*d) ∧
        x ∈ ({a,a+d,a+2*d} : Finset ℕ))
    let cut (S : Finset ℕ) (k : ℕ) := S.filter (fun x => k^2 < (diffs S x).card)
    ∀ (S : Finset ℕ), S ⊆ Icc 1 n → ∀ ks : List ℕ, (∀ j ∈ ks, 0 < j) →
      ∃ B : Fin (2*q*ks.sum) → Finset ℕ, S \ ks.foldl cut S ⊆ univ.biUnion B ∧
        ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  intro diffs cut S hS ks
  induction ks generalizing S with
  | nil =>
    intro _
    refine ⟨fun _ => ∅,by simp,fun i => ?_⟩
    have := i.isLt
    simp at this
  | cons k ks ih =>
    intro pos
    let T := cut S k
    let U := Icc 1 n \ (S \ T)
    have hT : T ⊆ S := filter_subset .. 
    have keep (x : ℕ) (hx : x ∈ Icc 1 n) (hu : x ∉ U) : x ∈ S \ T := by
      by_contra h
      exact hu (mem_sdiff.mpr ⟨hx,h⟩)
    have hk := pos k (List.mem_cons_self ..)
    obtain ⟨B,bc,bf⟩ := cover_outside_internal n q k hk f bound noFour U (diffs S)
      (fun x hx hu => le_of_not_gt (fun high =>
        (mem_sdiff.mp (keep x hx hu)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (keep x hx hu)).1,high⟩))) (by
        intro a d hd ha hn h₁ h₂ ua ub uc x hx
        have start := (mem_sdiff.mp (keep a (mem_Icc.mpr ⟨ha,by omega⟩) ua)).1
        have mid := (mem_sdiff.mp (keep (a+d) (mem_Icc.mpr ⟨by omega,by omega⟩) ub)).1
        have last := (mem_sdiff.mp (keep (a+2*d) (mem_Icc.mpr ⟨by omega,hn⟩) uc)).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,by omega⟩,a,start,mid,last,h₁,h₂,hx⟩)
    obtain ⟨F,fc,ff⟩ := ih T (hT.trans hS) (fun j hj => pos j (List.mem_cons_of_mem _ hj))
    have left : (S \ ks.foldl cut T) \ T ⊆ univ.biUnion B := by
      intro x hx
      obtain ⟨h₀,h₁⟩ := mem_sdiff.mp hx
      have hxS := (mem_sdiff.mp h₀).1
      exact bc (mem_sdiff.mpr ⟨hS hxS,fun hu => (mem_sdiff.mp hu).2 (mem_sdiff.mpr ⟨hxS,h₁⟩)⟩)
    have right : (S \ ks.foldl cut T) ∩ T ⊆ univ.biUnion F := by
      intro x hx
      obtain ⟨hs,ht⟩ := mem_inter.mp hx
      exact fc (mem_sdiff.mpr ⟨ht,(mem_sdiff.mp hs).2⟩)
    have both := combine_on_set B F left right bf ff
    have cost : 2*q*(k::ks).sum = q*(2*k)+2*q*ks.sum := by rw [List.sum_cons]; ring
    rw [cost]
    exact both

/-- An inclusion-minimal obstruction to k-coloring contains at every point
k monochromatic blocking triples for a coloring of the point's complement.
Their other two vertices are disjoint from those of every other triple. -/
theorem critical_fan (A : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    let valid (S : Finset ℕ) (c : ℕ → Fin k) := ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ S → c a = c (a+d) → c (a+d) = c (a+2*d) → False
    (¬ ∃ c, valid A c) → ∃ S ⊆ A, S.Nonempty ∧ (¬ ∃ c, valid S c) ∧
      ∀ x ∈ S, (∃ c, valid (S.erase x) c) ∧ ∃ a d : Fin k → ℕ,
        (∀ i, 0 < d i ∧ x ∈ ({a i,a i+d i,a i+2*d i} : Finset ℕ) ∧
          ({a i,a i+d i,a i+2*d i} : Finset ℕ) ⊆ S) ∧
        ∀ i j, i ≠ j → Disjoint (({a i,a i+d i,a i+2*d i} : Finset ℕ).erase x)
          (({a j,a j+d j,a j+2*d j} : Finset ℕ).erase x) := by
  classical
  intro valid bad
  let pool := A.powerset.filter (fun S => ¬ ∃ c, valid S c)
  obtain ⟨S,hS,minimal⟩ := pool.exists_min_image Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨hsub,hard⟩ := mem_filter.mp hS
  have subA := mem_powerset.mp hsub
  refine ⟨S,subA,?_,hard,?_⟩
  · by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    apply hard
    refine ⟨fun _ => ⟨0,hk⟩,fun a d _ htriple _ _ => ?_⟩
    have hmem := htriple (show a ∈ ({a,a+d,a+2*d} : Finset ℕ) by simp)
    simp [he] at hmem
  · intro x hx
    have smaller : ∃ c, valid (S.erase x) c := by
      by_contra h
      have hh := minimal _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset ..).trans subA),h⟩)
      exact (Nat.not_le_of_lt (card_erase_lt_of_mem hx)) hh
    refine ⟨smaller,?_⟩
    obtain ⟨c,hc⟩ := smaller
    have witness (i : Fin k) : ∃ a d : ℕ, 0 < d ∧
        x ∈ ({a,a+d,a+2*d} : Finset ℕ) ∧ ({a,a+d,a+2*d} : Finset ℕ) ⊆ S ∧
        ∀ y ∈ ({a,a+d,a+2*d} : Finset ℕ).erase x, c y = i := by
      let g := Function.update c x i
      have hn : ¬ valid S g := fun h => hard ⟨g,h⟩
      change ¬ (∀ a d : ℕ, 0 < d → ({a,a+d,a+2*d} : Finset ℕ) ⊆ S →
        g a = g (a+d) → g (a+d) = g (a+2*d) → False) at hn
      push Not at hn
      obtain ⟨a,d,hd,sub,h₁,h₂,-⟩ := hn
      let e : Finset ℕ := {a,a+d,a+2*d}
      have same (y : ℕ) (hy : y ∈ e) : g y = g a := by
        rcases (show y=a ∨ y=a+d ∨ y=a+2*d by simpa [e] using hy) with rfl|rfl|rfl
        · rfl
        · exact h₁.symm
        · exact (h₁.trans h₂).symm
      have hxE : x ∈ e := by
        by_contra no
        have agree {y : ℕ} (hy : y ∈ e) : g y = c y :=
          Function.update_of_ne (show y ≠ x from fun eq => no (eq ▸ hy)) _ _
        have ha : a ∈ e := by simp [e]
        have hb : a+d ∈ e := by simp [e]
        have hz : a+2*d ∈ e := by simp [e]
        exact hc a d hd (fun y hy => mem_erase.mpr ⟨fun eq => no (eq ▸ hy),sub hy⟩)
          ((agree ha).symm.trans (h₁.trans (agree hb))) ((agree hb).symm.trans (h₂.trans (agree hz)))
      refine ⟨a,d,hd,hxE,sub,fun y hy => ?_⟩
      obtain ⟨hne,hye⟩ := mem_erase.mp hy
      have h := (same y hye).trans (same x hxE).symm
      simpa [g,Function.update_of_ne hne] using h
    choose a d hd hit sub same using witness
    exact ⟨a,d,fun i => ⟨hd i,hit i,sub i⟩,fun i j hij => Finset.disjoint_left.mpr
      (fun y hy hy' => hij ((same i y hy).symm.trans (same j y hy')))⟩

private theorem cover_by_original_classes {n q k : ℕ} (S : Finset ℕ) (hs : S ⊆ Icc 1 n)
    (f : ℕ → ℕ) (bound : ∀ x ∈ Icc 1 n, f x < q)
    (classes : ∀ j : Fin q, ∃ c : ℕ → Fin k, ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ S.filter (fun x => f x = j.val) →
      c a = c (a+d) → c (a+d) = c (a+2*d) → False) :
    ∃ B : Fin (q*k) → Finset ℕ, S ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  choose c good using classes
  let index := Fintype.equivFinOfCardEq (α := Fin q × Fin k) (n := q*k) (by simp)
  let B (i : Fin (q*k)) := S.filter (fun x =>
    f x = (index.symm i).1.val ∧ c (index.symm i).1 x = (index.symm i).2)
  refine ⟨B,?_,fun i => ⟨(filter_subset ..).trans hs,?_⟩⟩
  · intro x hx
    let j : Fin q := ⟨f x,bound _ (hs hx)⟩
    exact mem_biUnion.mpr ⟨index (j,c j x),mem_univ _,by simp [B,j,hx]⟩
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,hm⟩
    have h₀ := mem_filter.mp (show a ∈ B i by simpa using hm 0 (by decide))
    have h₁ := mem_filter.mp (show a+d ∈ B i by simpa using hm 1 (by decide))
    have h₂ := mem_filter.mp (hm 2 (by decide) : a+2*d ∈ B i)
    apply good (index.symm i).1 a d hd _ (h₀.2.2.trans h₁.2.2.symm) (h₁.2.2.trans h₂.2.2.symm)
    exact insert_subset (mem_filter.mpr ⟨h₀.1,h₀.2.1⟩) (insert_subset
      (mem_filter.mpr ⟨h₁.1,h₁.2.1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h₂.1,h₂.2.1⟩)))

/-- A finite list of forbidden distances can be separated at every translate.
The dilation only needs to avoid one short modular interval per distance.
Two parity bits preserve midpoint equations within each tag. -/
theorem compress_steps (D : Finset ℕ) (positive : ∀ s ∈ D, 0 < s) :
    ∃ h : ℕ → ℕ, ∃ tag : ℕ → Fin 2 × Fin 2,
      (∀ a s, s ∈ D → h a ≠ h (a+s)) ∧ (∀ x, h x < 8*(D.card+1)) ∧
      ∀ x y z : ℕ, x+z = y+y → tag x = tag y → tag z = tag y →
        h x+h z = h y+h y := by
  classical
  let M := 4*(D.card+1)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (max (D.sup id+1) (2*M+3))
  have hP : 2*M+3 ≤ p := le_trans (le_max_right ..) hl
  have below (x : ℕ) (hx : x ∈ D) : x < p := by
    have hx' : x ≤ D.sup id := le_sup (f := id) hx
    have := le_trans (le_max_left ..) hl
    omega
  let : Fact p.Prime := ⟨hp⟩
  let w := p/M
  have hw : 0 < w := Nat.div_pos (by omega) hM
  have wm : w*M ≤ p := Nat.div_mul_le_self .. 
  have large : p < (w+1)*M := by
    have h := Nat.mod_add_div p M
    have hr := Nat.mod_lt p hM
    dsimp [w]
    nlinarith only [h,hr]
  let near := (range w).image (fun a : ℕ => (a : ZMod p)) ∪
    (range w).image (fun a : ℕ => -(a : ZMod p))
  have sizeNear : near.card ≤ 2*w := by
    apply (card_union_le ..).trans
    have h := card_image_le (s := range w) (f := fun a : ℕ => (a : ZMod p))
    have h' := card_image_le (s := range w) (f := fun a : ℕ => -(a : ZMod p))
    simp only [card_range] at h h'
    omega
  let bad (s : ℕ) := univ.filter (fun r : ZMod p => r*(s:ZMod p) ∈ near)
  have count (s : ℕ) (hs : s ∈ D) : (bad s).card ≤ 2*w := by
    have nonzero : (s:ZMod p) ≠ 0 := by
      intro eq
      have he := (ZMod.natCast_eq_natCast_iff' s 0 p).mp (by simpa using eq)
      have hs₀ := positive s hs
      rw [Nat.mod_eq_of_lt (below s hs),Nat.zero_mod] at he
      omega
    apply le_trans _ sizeNear
    apply card_le_card_of_injOn (fun r : ZMod p => r*(s:ZMod p))
    · exact fun r hr => (mem_filter.mp hr).2
    · exact fun _ _ _ _ eq => mul_right_cancel₀ nonzero eq
  have forbidden : (D.biUnion bad).card < (univ : Finset (ZMod p)).card := calc
    _ ≤ ∑ s ∈ D, (bad s).card := card_biUnion_le
    _ ≤ ∑ _ ∈ D, 2*w := sum_le_sum count
    _ = D.card*(2*w) := by simp
    _ < w*M := by dsimp [M]; nlinarith only [hw,Nat.zero_le (w*D.card)]
    _ ≤ p := wm
    _ = _ := by simp
  obtain ⟨r,-,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card forbidden
  let u (x : ℕ) := (r*(x : ZMod p)).val
  let h (x : ℕ) := u x/w
  let bit (x : ℕ) : Fin 2 := ⟨x%2,Nat.mod_lt _ (by decide)⟩
  let tag (x : ℕ) := (bit (u x),bit (h x))
  have castU (x : ℕ) : ((u x : ℕ) : ZMod p) = r*(x:ZMod p) := by simp [u]
  have uLt (x : ℕ) : u x < p := ZMod.val_lt _
  have dist {a b : ℕ} (bin : a/w=b/w) : (a:ZMod p)-(b:ZMod p) ∈ near := by
    have ha := Nat.mod_add_div a w
    have hb := Nat.mod_add_div b w
    have ra := Nat.mod_lt a hw
    have rb := Nat.mod_lt b hw
    rw [bin] at ha
    rcases le_total b a with hab | hab
    · exact mem_union_left _ (mem_image.mpr ⟨a-b,mem_range.mpr (by omega),Nat.cast_sub hab⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨b-a,mem_range.mpr (by omega),by rw [Nat.cast_sub hab]; abel⟩)
  refine ⟨h,tag,?_,?_,?_⟩
  · intro a s hs eq
    apply hr
    refine mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have sep := dist (a := u (a+s)) (b := u a) eq.symm
    simpa only [castU,Nat.cast_add,mul_add,add_sub_cancel_left] using sep
  · intro x
    have hw₁ : w+1 ≤ 2*w := by omega
    have len : p < w*(8*(D.card+1)) := calc
      _ < (w+1)*M := large
      _ ≤ (2*w)*M := Nat.mul_le_mul_right _ hw₁
      _ = _ := by dsimp [M]; ring
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    simpa only [Nat.mul_comm] using (uLt x).trans len
  · intro x y z eq t₁ t₂
    have parity (v v' : ℕ) (ht : tag v = tag v') :
        u v % 2 = u v' % 2 ∧ h v % 2 = h v' % 2 :=
      ⟨congrArg (fun s : Fin 2 × Fin 2 => s.1.val) ht,congrArg (fun s : Fin 2 × Fin 2 => s.2.val) ht⟩
    obtain ⟨a₁,b₁⟩ := parity _ _ t₁
    obtain ⟨a₂,b₂⟩ := parity _ _ t₂
    have modP : Nat.ModEq p (u x+u z) (u y+u y) := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      rw [Nat.cast_add,Nat.cast_add,castU,castU,castU,← mul_add,← mul_add,
        ← Nat.cast_add,← Nat.cast_add,eq]
    have modTwo : Nat.ModEq 2 (u x+u z) (u y+u y) := Nat.ModEq.add a₁ a₂
    have co : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have full := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨modP,modTwo⟩
    have eqU : u x+u z = u y+u y := full.eq_of_lt_of_lt (by have := uLt x; have := uLt z; omega)
      (by have := uLt y; omega)
    have rep (v : ℕ) : u v%w + w*h v = u v := Nat.mod_add_div .. 
    have rangeR (v : ℕ) : u v%w < w := Nat.mod_lt _ hw
    have two : Nat.ModEq 2 (h x+h z) (h y+h y) := Nat.ModEq.add b₁ b₂
    change (h x+h z)%2 = (h y+h y)%2 at two
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · have gap : h x+h z+2 ≤ h y+h y := by omega
      have hg := Nat.mul_le_mul_left w gap
      nlinarith only [hg,eqU,rep x,rep y,rep z,rangeR x,rangeR z,Nat.zero_le (u y%w)]
    · have gap : h y+h y+2 ≤ h x+h z := by omega
      have hg := Nat.mul_le_mul_left w gap
      nlinarith only [hg,eqU,rep x,rep y,rep z,rangeR y,Nat.zero_le (u x%w),Nat.zero_le (u z%w)]

/-- Compress a finite set into an interval quadratic in its cardinality.
Multiplication modulo a large prime separates the points into distinct
bins. Two parity bits suffice to preserve midpoint equations inside each
tag. This is a finite dilation argument of the type used for transferring
progression-free sets to arbitrary integer sets (O'Bryant, 2013). -/
theorem compress_midpoints (A : Finset ℕ) :
    ∃ h : ℕ → ℕ, ∃ tag : ℕ → Fin 2 × Fin 2, Set.InjOn h (A : Set ℕ) ∧
      (∀ x, h x < 8*(A.card+1)^2) ∧
      ∀ x y z : ℕ, x+z = y+y → tag x = tag y → tag z = tag y →
        h x+h z = h y+h y := by
  classical
  let D := ((A ×ˢ A).image (fun p : ℕ × ℕ => p.2-p.1)).erase 0
  have pos (s : ℕ) (hs : s ∈ D) : 0 < s := Nat.pos_of_ne_zero (mem_erase.mp hs).1
  have size : D.card ≤ A.card*A.card :=
    (card_le_card (erase_subset ..)).trans (card_image_le.trans_eq (card_product ..))
  obtain ⟨h,tag,sep,below,mid⟩ := compress_steps D pos
  have diff {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (lt : a < b) : h a ≠ h b := by
    have hd : b-a ∈ D := mem_erase.mpr ⟨by omega,
      mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
    simpa only [show a+(b-a)=b by omega] using sep a (b-a) hd
  refine ⟨h,tag,?_,fun x => (below x).trans_le (by nlinarith only [size,Nat.zero_le A.card]),mid⟩
  intro a ha b hb eq
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact (diff ha hb lt eq).elim
  · rfl
  · exact (diff hb ha gt eq.symm).elim

private theorem pull_back_midpoint_map {N t k : ℕ} (P : ℕ → ℕ → Prop) (h : ℕ → ℕ)
    (tag : ℕ → Fin 2 × Fin 2) (sep : ∀ a d, P a d → h a ≠ h (a+d))
    (below : ∀ x, h x < N) (mid : ∀ x y z : ℕ, x+z=y+y → tag x=tag y → tag z=tag y →
      h x+h z=h y+h y) (budget : 4*t ≤ k) (B : Fin t → Finset ℕ)
    (cover : Icc 1 N ⊆ univ.biUnion B)
    (free : ∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ c : ℕ → Fin k, ∀ a d, P a d → c a = c (a+d) → c (a+d) = c (a+2*d) → False := by
  classical
  have colors (x : ℕ) : ∃ i, h x+1 ∈ B i := by
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp (cover (mem_Icc.mpr ⟨by omega,by have := below x; omega⟩ :
      h x+1 ∈ Icc 1 (N)))
    exact ⟨i,hi⟩
  choose col mem using colors
  let idx := Fintype.equivFinOfCardEq (α := (Fin 2 × Fin 2) × Fin t) (n := 4*t) (by simp)
  let c (x : ℕ) := Fin.castLE budget (idx (tag x,col x))
  have labels {x y : ℕ} (hc : c x = c y) : (tag x,col x) = (tag y,col y) :=
    idx.injective (Fin.ext (congrArg (fun v : Fin k => v.val) hc))
  refine ⟨c,fun a d hd h₁ h₂ => ?_⟩
  have t₁ := labels h₁
  have t₂ := labels h₂
  have hm := mid a (a+d) (a+2*d) (by omega) (congrArg Prod.fst t₁) (congrArg Prod.fst t₂.symm)
  have injne := sep a d hd
  let i := col (a+d)
  have p₁ : h a+1 ∈ B i := by
    have hi : col a = i := congrArg Prod.snd t₁
    rw [← hi]
    exact mem a
  have p₂ : h (a+d)+1 ∈ B i := mem _
  have p₃ : h (a+2*d)+1 ∈ B i := by
    have hi : col (a+2*d) = i := congrArg Prod.snd t₂.symm
    rw [← hi]
    exact mem _
  have blocked (u v z : ℕ) (hu : u ∈ B i) (hv : v ∈ B i) (hz : z ∈ B i)
      (he : u+z = v+v) (lt : u < v) : False := by
    apply no_positive_step (by decide : 1 < 3) (free i)
    refine ⟨u,v-u,by omega,fun j hj => ?_⟩
    interval_cases j
    · simpa using hu
    · simpa [show u+(v-u)=v by omega] using hv
    · simpa [show u+2*(v-u)=z by omega] using hz
  rcases lt_or_gt_of_ne injne with hl | hr
  · exact blocked _ _ _ p₁ p₂ p₃ (by omega) (by omega)
  · exact blocked _ _ _ p₃ p₂ p₁ (by omega) (by omega)

/-- A palette for a short interval excludes every translate of every selected step. -/
theorem color_selected_steps (D : Finset ℕ) (positive : ∀ s ∈ D, 0 < s) {t k : ℕ}
    (budget : 4*t ≤ k) (B : Fin t → Finset ℕ) (cover : Icc 1 (8*(D.card+1)) ⊆ univ.biUnion B)
    (free : ∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ c : ℕ → Fin k, ∀ a s, s ∈ D → c a = c (a+s) → c (a+s) = c (a+2*s) → False := by
  obtain ⟨h,tag,sep,below,mid⟩ := compress_steps D positive
  exact pull_back_midpoint_map (fun _ s => s ∈ D) h tag sep below mid budget B cover free

/-- Pull an interval cover back to an arbitrary finite set. The two parity
bits increase the number of colors by a factor of four. -/
theorem pull_back_interval_colors (A : Finset ℕ) {t k : ℕ} (budget : 4*t ≤ k)
    (B : Fin t → Finset ℕ) (cover : Icc 1 (8*(A.card+1)^2) ⊆ univ.biUnion B)
    (free : ∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ c : ℕ → Fin k, ∀ a d : ℕ, 0 < d → ({a,a+d,a+2*d} : Finset ℕ) ⊆ A →
      c a = c (a+d) → c (a+d) = c (a+2*d) → False := by
  classical
  obtain ⟨h,tag,inj,below,mid⟩ := compress_midpoints A
  let P (a d : ℕ) := 0 < d ∧ ({a,a+d,a+2*d} : Finset ℕ) ⊆ A
  have sep (a d : ℕ) (hp : P a d) : h a ≠ h (a+d) := by
    obtain ⟨hd,sub⟩ := hp
    exact fun eq => (show a ≠ a+d by omega) (inj (sub (by simp)) (sub (by simp)) eq)
  obtain ⟨c,hc⟩ := pull_back_midpoint_map P h tag sep below mid budget B cover free
  exact ⟨c,fun a d hd sub => hc a d ⟨hd,sub⟩⟩

private theorem short_palette {d N : ℕ} (hd : 0 < d) (small : N ≤ 2^(2*d^2)) :
    ∃ t ≤ 2^(5*d), ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      ∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  obtain ⟨t,⟨B,cover,free⟩,price⟩ := short_range (n := N) (q := 2^(3*d)) hd le_rfl small
  have identity : ((2:ℝ)^(5*d))^(3/5:ℝ) = (2:ℝ)^(3*d) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
    push_cast
    congr 1
    ring
  have bound : t ≤ 2^(5*d) := by
    by_contra! h
    have lt : (2:ℝ)^(5*d) < t := by exact_mod_cast h
    have hh := Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ (2:ℝ)^(5*d)) lt (by norm_num : (0:ℝ) < 3/5)
    rw [identity] at hh
    exact hh.not_ge (by simpa using price)
  exact ⟨t,bound,B,cover,fun i => (free i).2⟩

/-- Even one surviving color-critical set must have quasipolynomially
many elements as a function of its unavailable palette, regardless of
how far apart those elements lie. -/
theorem critical_cardinality {A : Finset ℕ} {k d : ℕ} (hd : 0 < d) (hk : 2^(5*d+2) ≤ k)
    (hard : ¬ ∃ c : ℕ → Fin k, ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ A →
      c a = c (a+s) → c (a+s) = c (a+2*s) → False) :
    2^(2*d^2) < 8*(A.card+1)^2 := by
  by_contra! small
  obtain ⟨t,bound,B,cover,free⟩ := short_palette hd small
  apply hard
  apply pull_back_interval_colors A (le_trans (Nat.mul_le_mul_left 4 bound) ?_) B cover free
  simpa [pow_add,Nat.mul_comm] using hk

/-- A set that resists k colors must realize many different three-term progression steps. -/
theorem critical_step_count {A D : Finset ℕ} {k d : ℕ} (hd : 0 < d) (hk : 2^(5*d+2) ≤ k)
    (positive : ∀ s ∈ D, 0 < s)
    (hits : ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ A → s ∈ D)
    (hard : ¬ ∃ c : ℕ → Fin k, ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ A →
      c a = c (a+s) → c (a+s) = c (a+2*s) → False) :
    2^(2*d^2) < 8*(D.card+1) := by
  by_contra! small
  obtain ⟨t,bound,B,cover,free⟩ := short_palette hd small
  have budget : 4*t ≤ k := (Nat.mul_le_mul_left 4 bound).trans (by simpa [pow_add,Nat.mul_comm] using hk)
  obtain ⟨c,hc⟩ := color_selected_steps D positive budget B cover free
  exact hard ⟨c,fun a s hs sub => hc a s (hits a s hs sub)⟩



/-- The unresolved inputs persist through every finite peeling schedule
within the same color budget. Each surviving obstruction includes a
vertex-critical subset in one original four-term-free color class. -/
theorem ramsey_of_persistent_fans :
    let covers (n : ℕ) (S : Finset ℕ) (t : ℕ) := ∃ B : Fin t → Finset ℕ,
      S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3
    let valid (k : ℕ) (S : Finset ℕ) (c : ℕ → Fin k) := ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ S → c a = c (a+d) → c (a+d) = c (a+2*d) → False
    let cut (n : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) := S.filter (fun x => j^2 <
      ((Icc 1 n).filter (fun d => ∃ a ∈ S, a+d ∈ S ∧ a+2*d ∈ S ∧
        f a = f (a+d) ∧ f (a+d) = f (a+2*d) ∧ x ∈ ({a,a+d,a+2*d} : Finset ℕ))).card)
    (∃ σ D : ℝ, 1/2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ,
      (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) →
      (∀ k : ℕ, 0 < k → k^3 ≤ q^2 → ∀ ks : List ℕ, (∀ j ∈ ks, 0 < j) → ks.sum ≤ k →
        let core := ks.foldl (cut n f) (Icc 1 n)
        ¬ covers n core (q*k) ∧ ∃ j : Fin q, ∃ S ⊆ core.filter (fun x => f x = j.val),
          S.Nonempty ∧ (¬ ∃ c, valid k S c) ∧
          (∀ d : ℕ, 0 < d → 2^(5*d+2) ≤ k → 2^(2*d^2) < 8*(S.card+1)^2) ∧
          ∀ x ∈ S, (∃ c, valid k (S.erase x) c) ∧
          ∃ a d : Fin k → ℕ, (∀ i, 0 < d i ∧ x ∈ ({a i,a i+d i,a i+2*d i} : Finset ℕ) ∧
            ({a i,a i+d i,a i+2*d i} : Finset ℕ) ⊆ S) ∧ ∀ i l, i ≠ l →
            Disjoint (({a i,a i+d i,a i+2*d i} : Finset ℕ).erase x)
              (({a l,a l+d l,a l+2*d l} : Finset ℕ).erase x)) →
      ∃ t : ℕ, covers n (Icc 1 n) t ∧ (t:ℝ)^σ ≤ D*q) → H2 := by
  classical
  intro covers valid cut hard
  obtain ⟨σ,D,hσ,hD,hard⟩ := hard
  refine ⟨min σ (3/5),max D 3,lt_min hσ (by norm_num),lt_max_of_lt_left hD,?_⟩
  intro n q hn f bound noFour
  let core (ks : List ℕ) := ks.foldl (cut n f) (Icc 1 n)
  have finish {s K : ℝ} {t : ℕ} (cov : covers n (Icc 1 n) t) (hs : min σ (3/5) ≤ s)
      (hK : K ≤ max D 3) (price : (t:ℝ)^s ≤ K*q) :
      ∃ u : ℕ, ∃ F : Fin u → Finset ℕ, Icc 1 n ⊆ univ.biUnion F ∧
        (∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (u:ℝ)^(min σ (3/5)) ≤ max D 3*q := by
    obtain ⟨B,cover,free⟩ := cov
    obtain ⟨i,-,-⟩ := mem_biUnion.mp (cover (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Icc 1 n))
    have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by have := i.isLt; omega)
    exact ⟨t,B,cover,free,(Real.rpow_le_rpow_of_exponent_le ht hs).trans
      (price.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg q)))⟩
  by_cases cheap : ∃ k : ℕ, 0 < k ∧ k^3 ≤ q^2 ∧ ∃ ks : List ℕ,
      (∀ j ∈ ks, 0 < j) ∧ ks.sum ≤ k ∧ covers n (core ks) (q*k)
  · obtain ⟨k,hk,hscale,ks,hpos,hbudget,F,hfc,hff⟩ := cheap
    obtain ⟨B,bc,bf⟩ := peeling_cover n q f bound noFour (Icc 1 n) Subset.rfl ks hpos
    obtain ⟨G,gc,gf⟩ := combine_covers B F bc hfc bf hff
    apply finish (t := 2*q*ks.sum+q*k) ⟨G,gc,gf⟩ (min_le_right ..) (le_max_right ..)
    have ht : 2*q*ks.sum+q*k ≤ 3*q*k := calc
      _ ≤ 2*q*k+q*k := Nat.add_le_add_right (Nat.mul_le_mul_left (2*q) hbudget) _
      _ = _ := by ring
    have cube : (2*q*ks.sum+q*k)^3 ≤ (3*q)^5 := calc
      _ ≤ (3*q*k)^3 := Nat.pow_le_pow_left ht _
      _ = 27*q^3*k^3 := by ring
      _ ≤ 27*q^3*q^2 := Nat.mul_le_mul_left _ hscale
      _ ≤ (3*q)^5 := by ring_nf; omega
    have cast : ((2*q*ks.sum+q*k : ℕ) : ℝ)^3 ≤ (3*(q:ℝ))^5 := by exact_mod_cast cube
    have hh : ((((2*q*ks.sum+q*k : ℕ) : ℝ)^(3/5:ℝ))^5) ≤ (3*(q:ℝ))^5 := by
      rw [← Real.rpow_natCast (n := 5), ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
      simpa using cast
    by_contra! h
    exact (not_lt_of_ge hh) (pow_lt_pow_left₀ h (by positivity) (by decide))
  · apply Exists.elim (hard n q hn f bound noFour ?_) (fun t ⟨hc,hp⟩ =>
      finish hc (min_le_left ..) (le_max_left ..) hp)
    intro k hk hscale ks hpos hbudget
    let R := core ks
    have noCover : ¬ covers n R (q*k) := fun h => cheap ⟨k,hk,hscale,ks,hpos,hbudget,h⟩
    refine ⟨noCover,?_⟩
    have shrinks (l : List ℕ) (S : Finset ℕ) : l.foldl (cut n f) S ⊆ S := by
      induction l generalizing S with
      | nil => exact Subset.rfl
      | cons j js ih => exact (ih (cut n f S j)).trans (filter_subset ..)
    have fail : ∃ j : Fin q, ¬ ∃ c, valid k (R.filter (fun x => f x = j.val)) c := by
      by_contra! all
      exact noCover (cover_by_original_classes R (shrinks ks _) f bound all)
    obtain ⟨j,hj⟩ := fail
    obtain ⟨S,sub,nonempty,resists,fans⟩ := critical_fan _ k hk hj
    exact ⟨j,S,sub,nonempty,resists,(fun _ hd hbudget' => critical_cardinality hd hbudget' resists),fans⟩

/-- In a single original color class, a set that resists k colors forces
many distinct four-term steps between it and one fixed second color.
Three consecutive terms belong to the set and the fourth has that second
color. The progression may extend in either direction. -/
theorem critical_fourth_color {n q k d M : ℕ} (f : ℕ → ℕ) (j : Fin q) (S : Finset ℕ)
    (inside : S ⊆ Icc 1 n) (mono : ∀ x ∈ S, f x = j.val)
    (bound : ∀ x ∈ Icc 1 n, f x < q)
    (noFour : ¬ ∃ a s : ℕ, 0 < s ∧ ∀ i < 4, a+i*s ∈ Icc 1 n ∧ f (a+i*s) = f a)
    (hard : ¬ ∃ c : ℕ → Fin k, ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ S →
      c a = c (a+s) → c (a+s) = c (a+2*s) → False)
    (hd : 0 < d) (hk : 2^(5*d+3) ≤ k) (hM : 8*((q-1)*M+1) ≤ 2^(2*d^2)) :
    ∃ l : Fin q, l ≠ j ∧ M < ((Icc 1 n).filter (fun s => ∃ b ∈ Icc 1 n, b+3*s ≤ n ∧
      ((b ∈ S ∧ b+s ∈ S ∧ b+2*s ∈ S ∧ f (b+3*s) = l.val) ∨
       (b+s ∈ S ∧ b+2*s ∈ S ∧ b+3*s ∈ S ∧ f b = l.val)))).card := by
  classical
  let steps (l : Fin q) := (Icc 1 n).filter (fun s => ∃ b ∈ Icc 1 n, b+3*s ≤ n ∧
    ((b ∈ S ∧ b+s ∈ S ∧ b+2*s ∈ S ∧ f (b+3*s) = l.val) ∨
     (b+s ∈ S ∧ b+2*s ∈ S ∧ b+3*s ∈ S ∧ f b = l.val)))
  change ∃ l : Fin q, l ≠ j ∧ M < (steps l).card
  by_contra! few
  let others := (univ : Finset (Fin q)).erase j
  let D := others.biUnion steps
  have pos (s : ℕ) (hs : s ∈ D) : 0 < s := by
    obtain ⟨l,-,hl⟩ := mem_biUnion.mp hs
    exact (mem_Icc.mp (mem_filter.mp hl).1).1
  have size : D.card ≤ (q-1)*M := calc
    _ ≤ ∑ l ∈ others, (steps l).card := card_biUnion_le
    _ ≤ ∑ _ ∈ others, M := sum_le_sum (fun l hl => few l (mem_erase.mp hl).1)
    _ = others.card*M := by simp
    _ = (q-1)*M := by simp [others]
  have different {b s : ℕ} (hs : 0 < s) (lo : 1 ≤ b) (hi : b+3*s ≤ n)
      (h₀ : f b = j.val) (h₁ : f (b+s) = j.val) (h₂ : f (b+2*s) = j.val)
      (h₃ : f (b+3*s) = j.val) : False := by
    apply noFour
    refine ⟨b,s,hs,fun i hi' => ⟨mem_Icc.mpr ?_,?_⟩⟩
    · have := Nat.mul_le_mul_right s (show i ≤ 3 by omega)
      omega
    · interval_cases i <;> simp_all
  let side (x : ℕ) := decide (2*x ≤ n)
  have hits (a s : ℕ) (hs : 0 < s) (sub : ({a,a+s,a+2*s} : Finset ℕ) ⊆ S)
      (same : side a = side (a+2*s)) : s ∈ D := by
    have ha : a ∈ S := sub (by simp)
    have hb : a+s ∈ S := sub (by simp)
    have hc : a+2*s ∈ S := sub (by simp)
    have alo := (mem_Icc.mp (inside ha)).1
    have chi := (mem_Icc.mp (inside hc)).2
    have si : s ∈ Icc 1 n := mem_Icc.mpr ⟨hs,by omega⟩
    by_cases forward : a+3*s ≤ n
    · have he : a+3*s ∈ Icc 1 n := mem_Icc.mpr ⟨by omega,forward⟩
      let l : Fin q := ⟨f (a+3*s),bound _ he⟩
      have ne : l ≠ j := fun eq =>
        different hs alo forward (mono _ ha) (mono _ hb) (mono _ hc) (congrArg Fin.val eq)
      exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne,mem_univ _⟩,
        mem_filter.mpr ⟨si,a,inside ha,forward,Or.inl ⟨ha,hb,hc,rfl⟩⟩⟩
    · have back : s < a := by
        by_cases left : 2*a ≤ n
        · have right : 2*(a+2*s) ≤ n := by simpa [side,left] using same.symm
          omega
        · omega
      let b := a-s
      have h₁ : b+s = a := by dsimp [b]; omega
      have h₂ : b+2*s = a+s := by omega
      have h₃ : b+3*s = a+2*s := by omega
      have he : b ∈ Icc 1 n := mem_Icc.mpr ⟨by dsimp [b]; omega,by omega⟩
      let l : Fin q := ⟨f b,bound _ he⟩
      have ne : l ≠ j := by
        intro eq
        apply different hs (mem_Icc.mp he).1 (h₃ ▸ chi) (congrArg Fin.val eq)
        · simpa only [h₁] using mono _ ha
        · simpa only [h₂] using mono _ hb
        · simpa only [h₃] using mono _ hc
      exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne,mem_univ _⟩,mem_filter.mpr
        ⟨si,b,he,h₃ ▸ chi,Or.inr ⟨h₁ ▸ ha,h₂ ▸ hb,h₃ ▸ hc,rfl⟩⟩⟩
  have small : 8*(D.card+1) ≤ 2^(2*d^2) :=
    (Nat.mul_le_mul_left 8 (Nat.add_le_add_right size 1)).trans hM
  obtain ⟨t,price,B,cover,free⟩ := short_palette hd small
  obtain ⟨c,hc⟩ := color_selected_steps D pos le_rfl B cover free
  have budget : 2*(4*t) ≤ k := calc
    _ ≤ 2*(4*2^(5*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ price)
    _ = 2^(5*d+3) := by rw [pow_add]; ring
    _ ≤ k := hk
  let idx := Fintype.equivFinOfCardEq (α := Bool × Fin (4*t)) (n := 2*(4*t)) (by simp)
  let label (x : ℕ) := Fin.castLE budget (idx (side x,c x))
  have labels {x y : ℕ} (eq : label x = label y) : (side x,c x) = (side y,c y) :=
    idx.injective (Fin.ext (congrArg (fun v : Fin k => v.val) eq))
  apply hard
  refine ⟨label,fun a s hs sub eq₁ eq₂ => ?_⟩
  exact hc a s (hits a s hs sub (congrArg Prod.fst (labels (eq₁.trans eq₂))))
    (congrArg Prod.snd (labels eq₁)) (congrArg Prod.snd (labels eq₂))


/-- It suffices to handle persistent obstructions whose surviving critical
sets generate many distinct four-term steps to a fixed second color. -/
theorem ramsey_of_fourth_color_steps :
    let covers (n : ℕ) (S : Finset ℕ) (t : ℕ) := ∃ B : Fin t → Finset ℕ,
      S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3
    let valid (k : ℕ) (S : Finset ℕ) (c : ℕ → Fin k) := ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ S → c a = c (a+d) → c (a+d) = c (a+2*d) → False
    let cut (n : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) := S.filter (fun x => j^2 <
      ((Icc 1 n).filter (fun d => ∃ a ∈ S, a+d ∈ S ∧ a+2*d ∈ S ∧
        f a = f (a+d) ∧ f (a+d) = f (a+2*d) ∧ x ∈ ({a,a+d,a+2*d} : Finset ℕ))).card)
    let steps (n : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (l : ℕ) := (Icc 1 n).filter (fun s =>
      ∃ b ∈ Icc 1 n, b+3*s ≤ n ∧
        ((b ∈ S ∧ b+s ∈ S ∧ b+2*s ∈ S ∧ f (b+3*s) = l) ∨
         (b+s ∈ S ∧ b+2*s ∈ S ∧ b+3*s ∈ S ∧ f b = l)))
    (∃ σ D : ℝ, 1/2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ,
      (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) →
      (∀ k : ℕ, 0 < k → k^3 ≤ q^2 → ∀ ks : List ℕ, (∀ j ∈ ks, 0 < j) → ks.sum ≤ k →
        let core := ks.foldl (cut n f) (Icc 1 n)
        ¬ covers n core (q*k) ∧ ∃ j : Fin q, ∃ S ⊆ core.filter (fun x => f x = j.val),
          S.Nonempty ∧ (¬ ∃ c, valid k S c) ∧
          (∀ d : ℕ, 0 < d → 2^(5*d+2) ≤ k → 2^(2*d^2) < 8*(S.card+1)^2) ∧
          (∀ d M : ℕ, 0 < d → 2^(5*d+3) ≤ k → 8*((q-1)*M+1) ≤ 2^(2*d^2) →
            ∃ l : Fin q, l ≠ j ∧ M < (steps n f S l.val).card) ∧
          ∀ x ∈ S, (∃ c, valid k (S.erase x) c) ∧
          ∃ a d : Fin k → ℕ, (∀ i, 0 < d i ∧ x ∈ ({a i,a i+d i,a i+2*d i} : Finset ℕ) ∧
            ({a i,a i+d i,a i+2*d i} : Finset ℕ) ⊆ S) ∧ ∀ i l, i ≠ l →
            Disjoint (({a i,a i+d i,a i+2*d i} : Finset ℕ).erase x)
              (({a l,a l+d l,a l+2*d l} : Finset ℕ).erase x)) →
      ∃ t : ℕ, covers n (Icc 1 n) t ∧ (t:ℝ)^σ ≤ D*q) → H2 := by
  classical
  intro covers valid cut steps hard
  obtain ⟨σ,D,hσ,hD,hard⟩ := hard
  apply ramsey_of_persistent_fans
  refine ⟨σ,D,hσ,hD,?_⟩
  intro n q hn f bound noFour old
  apply hard n q hn f bound noFour
  intro k hk hscale ks pos sum
  obtain ⟨noCover,j,S,sub,nonempty,resists,hcard,fans⟩ := old k hk hscale ks pos sum
  refine ⟨noCover,j,S,sub,nonempty,resists,hcard,?_,fans⟩
  have shrinks (l : List ℕ) (T : Finset ℕ) : l.foldl (cut n f) T ⊆ T := by
    induction l generalizing T with
    | nil => exact Subset.rfl
    | cons i is ih => exact (ih (cut n f T i)).trans (filter_subset ..)
  have inside : S ⊆ Icc 1 n := sub.trans ((filter_subset ..).trans (shrinks ks _))
  have mono (x : ℕ) (hx : x ∈ S) : f x = j.val := (mem_filter.mp (sub hx)).2
  intro d M hd hbudget cap
  exact critical_fourth_color f j S inside mono bound noFour resists hd hbudget cap

/-- Each prescribed fourth point forbids at most one earlier label at x.
If the point lies below x, the earlier neighbor is the midpoint. If it
lies above x, the earlier neighbor is its reflection in x. -/
theorem local_endpoint_labels (n M : ℕ) (Y : ℕ → Finset ℕ) (size : ∀ x ≤ n, (Y x).card ≤ M) :
    ∃ c : ℕ → Fin (M+1), ∀ a s : ℕ, 0 < s → a+2*s ≤ n →
      (a+3*s ∈ Y (a+2*s) ∨ ∃ y ∈ Y (a+s), y+s=a) →
      c a = c (a+s) → c (a+s) = c (a+2*s) → False := by
  classical
  let prev (x y : ℕ) := if y < x then (x+y)/2 else 2*x-y
  have build (N : ℕ) : N ≤ n → ∃ c : ℕ → Fin (M+1),
      ∀ x ≤ N, ∀ y ∈ Y x, prev x y < x → c x ≠ c (prev x y) := by
    induction N with
    | zero => exact fun _ => ⟨fun _ => 0,fun x hx y _ h => by omega⟩
    | succ N ih =>
      intro hN
      obtain ⟨c,hc⟩ := ih (by omega)
      let used := (Y (N+1)).image (fun y => c (prev (N+1) y))
      have count : used.card < (univ : Finset (Fin (M+1))).card := by
        simpa only [card_univ,Fintype.card_fin] using
          (card_image_le (s := Y (N+1)) (f := fun y => c (prev (N+1) y))).trans_lt
            (Nat.lt_succ_of_le (size _ hN))
      obtain ⟨i,-,fresh⟩ := exists_mem_notMem_of_card_lt_card count
      refine ⟨fun x => if x=N+1 then i else c x,?_⟩
      intro x hx y hy hprev
      by_cases top : x=N+1
      · subst x
        simp only [if_neg (by omega : prev (N+1) y ≠ N+1)]
        intro eq
        exact fresh (mem_image.mpr ⟨y,hy,eq.symm⟩)
      · simp only [if_neg top,if_neg (by omega : prev x y ≠ N+1)]
        exact hc x (by omega) y hy hprev
  obtain ⟨c,hc⟩ := build n le_rfl
  refine ⟨c,?_⟩
  intro a s hs hn hit eq₁ eq₂
  rcases hit with h | ⟨y,hy,hy'⟩
  · have pre : prev (a+2*s) (a+3*s) = a+s := by
      simp only [prev,if_neg (by omega : ¬ a+3*s < a+2*s)]
      omega
    have ne := hc _ hn _ h (by rw [pre]; omega)
    rw [pre] at ne
    exact ne eq₂.symm
  · have pre : prev (a+s) y = a := by
      simp only [prev,if_pos (by omega : y < a+s)]
      omega
    have ne := hc _ (by omega : a+s ≤ n) _ hy (by rw [pre]; omega)
    rw [pre] at ne
    exact ne eq₁.symm

/-- For a common endpoint set Y, one extra color beyond its cardinality
breaks every triple that one of these points extends in either direction. -/
theorem endpoint_labels (n : ℕ) (Y : Finset ℕ) :
    ∃ c : ℕ → Fin (Y.card+1), ∀ a s : ℕ, 0 < s → a+2*s ≤ n →
      (a+3*s ∈ Y ∨ ∃ y ∈ Y, y+s=a) →
      c a = c (a+s) → c (a+s) = c (a+2*s) → False :=
  local_endpoint_labels n Y.card (fun _ => Y) (fun _ _ => le_rfl)

/-- It suffices to hit triples with both ends in the same half. An endpoint
outside the left boundary is excluded by requiring y+s=a in the backward
orientation and taking Y inside the interval when that restriction is needed. -/
theorem endpoint_half_cover {n : ℕ} (S Y : Finset ℕ) (inside : S ⊆ Icc 1 n)
    (hit : ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ S →
      (2*a ≤ n ↔ 2*(a+2*s) ≤ n) → (a+3*s ∈ Y ∨ ∃ y ∈ Y, y+s=a)) :
    ∃ c : ℕ → Fin (2*(Y.card+1)), ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ S →
      c a = c (a+s) → c (a+s) = c (a+2*s) → False := by
  classical
  obtain ⟨col,good⟩ := endpoint_labels n Y
  let idx := Fintype.equivFinOfCardEq (α := Bool × Fin (Y.card+1)) (n := 2*(Y.card+1)) (by simp)
  let tag (x : ℕ) := (decide (2*x ≤ n),col x)
  refine ⟨fun x => idx (tag x),?_⟩
  intro a s hs sub eq₁ eq₂
  have p := idx.injective eq₁
  have q := idx.injective eq₂
  have side : decide (2*a ≤ n) = decide (2*(a+2*s) ≤ n) := congrArg Prod.fst (p.trans q)
  have same : 2*a ≤ n ↔ 2*(a+2*s) ≤ n := by simpa using side
  have end_mem : a+2*s ∈ S := sub (by simp)
  exact good a s hs (mem_Icc.mp (inside end_mem)).2 (hit a s hs sub same)
    (congrArg Prod.snd p) (congrArg Prod.snd q)

private def place (x a s : ℕ) : Fin 3 :=
  if x = a then 0 else if x = a+s then 1 else 2

/-- A vertex, its position in a triple, and one fourth endpoint determine the triple. -/
private theorem recover_incidence {x a b s t y : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hx : x=a ∨ x=a+s ∨ x=a+2*s) (hx' : x=b ∨ x=b+t ∨ x=b+2*t)
    (ha : y=a+3*s ∨ y+s=a) (hb : y=b+3*t ∨ y+t=b)
    (hp : place x a s = place x b t) : (a,s) = (b,t) := by
  have aligned : (x=a ∧ x=b) ∨ (x=a+s ∧ x=b+t) ∨ (x=a+2*s ∧ x=b+2*t) := by
    unfold place at hp
    split_ifs at hp <;> try norm_num at hp <;> omega
  rcases aligned with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;> rcases ha with u' | u' <;>
    rcases hb with v' | v' <;> exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- The possible fourth endpoints may be chosen separately at every vertex.
If every triple through x meets its endpoint list and that list has at most
h²/3 entries, the whole set admits a coloring with 2h colors. -/
theorem color_of_endpoint_lists (S : Finset ℕ) (Y : ℕ → Finset ℕ) (h : ℕ) (hh : 0 < h)
    (size : ∀ x ∈ S, 3*(Y x).card ≤ h^2)
    (hit : ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ S →
      ∀ x ∈ ({a,a+s,a+2*s} : Finset ℕ), ∃ y ∈ Y x, y=a+3*s ∨ y+s=a) :
    ∃ c : ℕ → Fin (2*h), ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ S →
      c a = c (a+s) → c (a+s) = c (a+2*s) → False := by
  classical
  let triple (p : ℕ × ℕ) : Finset ℕ := {p.1,p.1+p.2,p.1+2*p.2}
  let pairs := (S ×ˢ Icc 1 (S.sup id)).filter (fun p => triple p ⊆ S)
  let edge (p : ℕ × ℕ) := (univ : Finset ↥S).filter (fun v => v.val ∈ triple p)
  let E := pairs.image edge
  have hpairs {p : ℕ × ℕ} (hp : p ∈ pairs) : 0 < p.2 ∧ triple p ⊆ S :=
    ⟨(mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).2).1,(mem_filter.mp hp).2⟩
  have hpairs' {a s : ℕ} (hs : 0 < s) (sub : triple (a,s) ⊆ S) : (a,s) ∈ pairs := by
    have ht : a+2*s ∈ S := sub (by simp [triple])
    have hb : a+2*s ≤ S.sup id := le_sup (f := id) ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (by simp [triple]),mem_Icc.mpr ⟨hs,by omega⟩⟩,sub⟩
  have memEdge (p : ℕ × ℕ) (v : ↥S) : v ∈ edge p ↔ v.val ∈ triple p := by simp [edge]
  have three (e : Finset ↥S) (he : e ∈ E) : e.card = 3 := by
    obtain ⟨⟨a,s⟩,hs,rfl⟩ := mem_image.mp he
    obtain ⟨positive,sub⟩ := hpairs hs
    change 0 < s at positive
    have imageTriple : (edge (a,s)).image Subtype.val = triple (a,s) := by
      ext x
      constructor
      · rintro hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        exact (memEdge _ _).mp hv
      · intro hx
        exact mem_image.mpr ⟨⟨x,sub hx⟩,(memEdge _ _).mpr hx,rfl⟩
    rw [← card_image_of_injective _ Subtype.val_injective,imageTriple]
    exact card_eq_three.mpr ⟨a,a+s,a+2*s,by omega,by omega,by omega,rfl⟩
  have degree (x : ↥S) : (E.filter (fun e => x ∈ e)).card ≤ h^2 := by
    let I := pairs.filter (fun p => x ∈ edge p)
    have pre : E.filter (fun e => x ∈ e) ⊆ I.image edge := by
      intro e he
      obtain ⟨⟨p,hp,rfl⟩,hx⟩ := (show (∃ p ∈ pairs, edge p=e) ∧ x ∈ e from
        ⟨mem_image.mp (mem_filter.mp he).1,(mem_filter.mp he).2⟩)
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩,rfl⟩
    have info (p : ↥I) : 0 < p.val.2 ∧ triple p.val ⊆ S ∧ x.val ∈ triple p.val := by
      obtain ⟨hp,hx⟩ := mem_filter.mp p.property
      exact ⟨(hpairs hp).1,(hpairs hp).2,(memEdge _ _).mp hx⟩
    have witness (p : ↥I) : ∃ y ∈ Y x.val, y=p.val.1+3*p.val.2 ∨ y+p.val.2=p.val.1 :=
      hit p.val.1 p.val.2 (info p).1 (info p).2.1 x.val (info p).2.2
    let code (p : ↥I) : ↥(Y x.val) × Fin 3 :=
      (⟨(witness p).choose,(witness p).choose_spec.1⟩,place x.val p.val.1 p.val.2)
    have inject : Function.Injective code := by
      intro p r eq
      have left := congrArg (fun z : ↥(Y x.val) × Fin 3 => z.1.val) eq
      change (witness p).choose = (witness r).choose at left
      have hp := (witness p).choose_spec.2
      rw [left] at hp
      apply Subtype.ext
      apply recover_incidence (info p).1 (info r).1 _ _ hp (witness r).choose_spec.2 (congrArg Prod.snd eq)
      · simpa only [triple,mem_insert,mem_singleton] using (info p).2.2
      · simpa only [triple,mem_insert,mem_singleton] using (info r).2.2
    have count := Fintype.card_le_of_injective code inject
    have small : I.card ≤ 3*(Y x.val).card := by simpa [Nat.mul_comm] using count
    exact (card_mono pre).trans (card_image_le.trans (small.trans (size x.val x.property)))
  obtain ⟨c,hc⟩ := color_triples E h hh three degree
  let label (x : ℕ) : Fin (2*h) := if hx : x ∈ S then c ⟨x,hx⟩ else ⟨0,by omega⟩
  refine ⟨label,fun a s hs sub eq₁ eq₂ => ?_⟩
  apply hc (edge (a,s)) (mem_image.mpr ⟨(a,s),hpairs' hs sub,rfl⟩)
  refine ⟨label (a+s),fun v hv => ?_⟩
  have cases := (memEdge _ _).mp hv
  change v.val ∈ ({a,a+s,a+2*s} : Finset ℕ) at cases
  have hy : label v.val = c v := by simp [label,v.property]
  rw [← hy]
  rcases (by simpa only [mem_insert,mem_singleton] using cases : v.val=a ∨ v.val=a+s ∨ v.val=a+2*s) with e | e | e
  · exact e ▸ eq₁
  · rw [e]
  · exact e ▸ eq₂.symm

/-- Additive accounting for independently colored cells. The support of a
cell can be arbitrary. Distinct cells receive disjoint palettes. -/

theorem cover_with_local_palettes {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (cell : I → Finset ℕ) (m : I → ℕ)
    (inside : ∀ i, cell i ⊆ Icc 1 n) (cover : Icc 1 n ⊆ univ.biUnion cell)
    (colors : ∀ i, ∃ c : ℕ → Fin (m i), ∀ a s : ℕ, 0 < s →
      ({a,a+s,a+2*s} : Finset ℕ) ⊆ cell i →
      c a = c (a+s) → c (a+s) = c (a+2*s) → False) :
    ∃ B : Fin (∑ i, m i) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  choose c good using colors
  let index := Fintype.equivFinOfCardEq (α := (i : I) × Fin (m i)) (n := ∑ i, m i) (by simp)
  let B (t : Fin (∑ i, m i)) := (cell (index.symm t).1).filter
    (fun x => c (index.symm t).1 x = (index.symm t).2)
  refine ⟨B,?_,fun t => ⟨(filter_subset ..).trans (inside _),?_⟩⟩
  · intro x hx
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp (cover hx)
    refine mem_biUnion.mpr ⟨index ⟨i,c i x⟩,mem_univ _,?_⟩
    dsimp only [B]
    rw [index.symm_apply_apply]
    exact mem_filter.mpr ⟨hi,rfl⟩
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,s,hs,hm⟩
    have h₀ := mem_filter.mp (show a ∈ B t by simpa using hm 0 (by decide))
    have h₁ := mem_filter.mp (show a+s ∈ B t by simpa using hm 1 (by decide))
    have h₂ := mem_filter.mp (hm 2 (by decide) : a+2*s ∈ B t)
    exact good (index.symm t).1 a s hs
      (insert_subset h₀.1 (insert_subset h₁.1 (singleton_subset_iff.mpr h₂.1)))
      (h₀.2.trans h₁.2.symm) (h₁.2.trans h₂.2.symm)

/-- A local criterion available at cost 2h in each half suffices for H2
if every dispersed vertex-critical set can be excluded there. The integer
h is exactly the floor of q^(2/3), also for the small positive q. -/
theorem ramsey_of_dispersed_half_classes (P : ℕ → Finset ℕ → Prop) :
    let valid (k : ℕ) (S : Finset ℕ) := ∃ c : ℕ → Fin k, ∀ a s : ℕ, 0 < s →
      ({a,a+s,a+2*s} : Finset ℕ) ⊆ S → c a = c (a+s) → c (a+s) = c (a+2*s) → False
    (∀ h S, 0 < h → P h S → valid (2*h) S) →
    (∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ, (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a s : ℕ, 0 < s ∧ ∀ i < 4, a+i*s ∈ Icc 1 n ∧ f (a+i*s) = f a) →
      let h := Nat.nthRoot 3 (q^2)
      ∀ (j : Fin q) (b : Bool) (S : Finset ℕ), S ⊆ Icc 1 n → S.Nonempty →
        (∀ x ∈ S, f x = j.val ∧ decide (2*x ≤ n) = b) →
        (∀ x ∈ S, valid (2*h) (S.erase x)) → ¬ P h S → ¬ valid (2*h) S → False) → H2 := by
  classical
  intro valid cheap dispersed
  refine ⟨3/5,4,by norm_num,by norm_num,?_⟩
  intro n q hn f bound noFour
  have hq : 0 < q := (Nat.zero_le (f 1)).trans_lt (bound 1 (mem_Icc.mpr ⟨by decide,by omega⟩))
  let h := Nat.nthRoot 3 (q^2)
  have hpos : 0 < h := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    (by change (1:ℕ)^3 ≤ q^2; simpa only [one_pow] using (show 1 ≤ q^2 from pow_pos hq 2))
  have hscale : h^3 ≤ q^2 := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  let cell (i : Fin q × Bool) := (Icc 1 n).filter (fun x => f x = i.1.val ∧ decide (2*x ≤ n) = i.2)
  have allCells : Icc 1 n ⊆ univ.biUnion cell := by
    intro x hx
    exact mem_biUnion.mpr ⟨(⟨f x,bound x hx⟩,decide (2*x ≤ n)),mem_univ _,mem_filter.mpr ⟨hx,rfl,rfl⟩⟩
  have good (i : Fin q × Bool) : valid (2*h) (cell i) := by
    by_contra bad
    obtain ⟨S,sub,ne,hard,fan⟩ := critical_fan (cell i) (2*h) (by omega) bad
    have homogeneous (x : ℕ) (hx : x ∈ S) : f x = i.1.val ∧ decide (2*x ≤ n) = i.2 :=
      (mem_filter.mp (sub hx)).2
    exact dispersed n q hn f bound noFour i.1 i.2 S (sub.trans (filter_subset ..)) ne homogeneous
      (fun x hx => (fan x hx).1) (fun admits => hard (cheap h S hpos admits)) hard
  obtain ⟨B,cover,free⟩ := cover_with_local_palettes cell (fun _ => 2*h) (fun _ => filter_subset ..) allCells good
  refine ⟨_,B,cover,free,?_⟩
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,smul_eq_mul]
  have cube : ((q*2)*(2*h))^3 ≤ (4*q)^5 := calc
    _ = 64*q^3*h^3 := by ring
    _ ≤ 64*q^3*q^2 := Nat.mul_le_mul_left _ hscale
    _ ≤ (4*q)^5 := by ring_nf; omega
  have cast : (((q*2)*(2*h) : ℕ) : ℝ)^3 ≤ (4*(q:ℝ))^5 := by exact_mod_cast cube
  have hh : ((((q*2)*(2*h) : ℕ) : ℝ)^(3/5:ℝ))^5 ≤ (4*(q:ℝ))^5 := by
    rw [← Real.rpow_natCast (n := 5), ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
    simpa using cast
  by_contra! larger
  exact (not_lt_of_ge hh) (pow_lt_pow_left₀ larger (by positivity) (by decide))

/-- Another route to H2 permits a different refinement budget for every
original color and half. Any positive fixed power saving in the sum suffices. -/
theorem ramsey_of_weighted_half_refinements {ε C : ℝ} (hε : 0 < ε) (h₂ : ε < 2) (hC : 0 < C)
    (localBound : ∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ, (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a s : ℕ, 0 < s ∧ ∀ i < 4, a+i*s ∈ Icc 1 n ∧ f (a+i*s) = f a) →
      let cell (i : Fin q × Bool) := (Icc 1 n).filter
        (fun x => f x = i.1.val ∧ decide (2*x ≤ n) = i.2)
      ∃ m : Fin q × Bool → ℕ, ((∑ i, m i : ℕ) : ℝ) ≤ C*(q:ℝ)^(2-ε) ∧
        ∀ i, ∃ c : ℕ → Fin (m i), ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ cell i →
          c a = c (a+s) → c (a+s) = c (a+2*s) → False) : H2 := by
  classical
  have he : 0 < 2-ε := sub_pos.mpr h₂
  have hσ : (1:ℝ)/2 < 1/(2-ε) := (div_lt_div_iff₀ (by norm_num) he).mpr (by linarith)
  refine ⟨1/(2-ε),C^(1/(2-ε)),hσ,Real.rpow_pos_of_pos hC _,?_⟩
  intro n q hn f bound noFour
  let cell (i : Fin q × Bool) := (Icc 1 n).filter (fun x => f x = i.1.val ∧ decide (2*x ≤ n) = i.2)
  have allCells : Icc 1 n ⊆ univ.biUnion cell := by
    intro x hx
    exact mem_biUnion.mpr ⟨(⟨f x,bound x hx⟩,decide (2*x ≤ n)),mem_univ _,mem_filter.mpr ⟨hx,rfl,rfl⟩⟩
  obtain ⟨m,price,colors⟩ := localBound n q hn f bound noFour
  obtain ⟨B,cover,free⟩ := cover_with_local_palettes cell m (fun _ => filter_subset ..) allCells colors
  refine ⟨_,B,cover,free,?_⟩
  calc
    _ ≤ (C*(q:ℝ)^(2-ε))^(1/(2-ε)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) price (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hC.le (by positivity),← Real.rpow_mul (Nat.cast_nonneg _)]
      rw [show (2-ε)*(1/(2-ε))=1 by field_simp,Real.rpow_one]

/-- A sufficient remaining input for H2 is to color each deletion-minimal
half-class for which no small pointwise lists of fourth endpoints suffice. -/
theorem ramsey_of_missing_endpoint_lists :
    let admits (h : ℕ) (S : Finset ℕ) := ∃ Y : ℕ → Finset ℕ,
      (∀ x ∈ S, 3*(Y x).card ≤ h^2) ∧ ∀ a s : ℕ, 0 < s →
        ({a,a+s,a+2*s} : Finset ℕ) ⊆ S → ∀ x ∈ ({a,a+s,a+2*s} : Finset ℕ),
          ∃ y ∈ Y x, y=a+3*s ∨ y+s=a
    let valid (k : ℕ) (S : Finset ℕ) := ∃ c : ℕ → Fin k, ∀ a s : ℕ, 0 < s →
      ({a,a+s,a+2*s} : Finset ℕ) ⊆ S → c a=c (a+s) → c (a+s)=c (a+2*s) → False
    (∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ, (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a s : ℕ, 0 < s ∧ ∀ i < 4, a+i*s ∈ Icc 1 n ∧ f (a+i*s)=f a) →
      let h := Nat.nthRoot 3 (q^2)
      ∀ (j : Fin q) (b : Bool) (S : Finset ℕ), S ⊆ Icc 1 n → S.Nonempty →
        (∀ x ∈ S, f x=j.val ∧ decide (2*x ≤ n)=b) →
        (∀ x ∈ S, valid (2*h) (S.erase x)) → ¬ admits h S → valid (2*h) S) → H2 := by
  intro admits valid remaining
  apply ramsey_of_dispersed_half_classes admits
  · rintro h S hh ⟨Y,size,hit⟩
    exact color_of_endpoint_lists S Y h hh size hit
  · intro n q hn f bound noFour h j b S inside ne mono erased dispersed hard
    exact hard (remaining n q hn f bound noFour j b S inside ne mono erased dispersed)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1
