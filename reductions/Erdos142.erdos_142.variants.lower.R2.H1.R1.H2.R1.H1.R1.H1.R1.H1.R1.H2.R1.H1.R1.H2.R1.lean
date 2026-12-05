import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.




/-! One-coordinate gain amplification, following OpenAI Progressions (3344da59991e).
Registry translation by Thomas Fredrickson with Codex. -/

/- Prime subinterval selection for the one-dimensional relative patch base. -/
namespace Erdos142Lifting

open scoped BigOperators

lemma sum_blocks (f : ℕ → ℝ) (P t : ℕ) :
    (∑ x ∈ Finset.range (t * P), f x) =
      ∑ b ∈ Finset.range t, ∑ j ∈ Finset.range P, f (b * P + j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem exists_dense_block {N P : ℕ} {a δ : ℝ}
    (ha : 0 ≤ a) (f : ℕ → ℝ) (hf : ∀ i < N, f i ≤ 1)
    (hmean : (a + δ) * N ≤ ∑ i ∈ Finset.range N, f i)
    (hrem : (N % P : ℕ) < δ * (N : ℝ)) :
    ∃ b : ℕ, (b + 1) * P ≤ N ∧ a * P ≤ ∑ j ∈ Finset.range P, f (b * P + j) := by
  let t := N / P
  have hN : t * P + N % P = N := by simpa [t, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N P
  by_contra! h
  have hb : ∀ b ∈ Finset.range t, (∑ j ∈ Finset.range P, f (b * P + j)) ≤ a * P := by
    intro b hb
    apply le_of_lt (h b ?_)
    exact (Nat.mul_le_mul_right P (Finset.mem_range.mp hb)).trans (by omega)
  have hblocks := Finset.sum_le_sum hb
  rw [← sum_blocks, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hblocks
  have htail : (∑ j ∈ Finset.range (N % P), f (t * P + j)) ≤ ((N % P : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (N % P), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        apply hf
        have := Finset.mem_range.mp hj
        omega
      _ = _ := by simp
  have hsum := Finset.sum_range_add f (t * P) (N % P)
  rw [hN] at hsum
  have hle : (t : ℝ) * P ≤ N := by exact_mod_cast (show t * P ≤ N by omega)
  nlinarith [mul_le_mul_of_nonneg_left hle ha]

lemma sixteen_le_exp_four : (16 : ℝ) ≤ Real.exp 4 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
       _ ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h _
       _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num

/-- The prime has sufficient side length for the absolute rule, leaves less than
the available surplus in an incomplete final block, and keeps enough relative length
to compose with an absolute slice of cost p. -/
theorem exists_prime_block_size {p : ℝ} (hp : 2 ≤ p) {N : ℕ}
    (hN : Real.exp ((p + 2) ^ 2) ≤ (N : ℝ)) :
    ∃ P : ℕ, Nat.Prime P ∧ Real.exp p ≤ P ∧
      (N % P : ℕ) < Real.exp (-p) * (N : ℝ) ∧
      Real.exp (-((p + 2) ^ 2)) * (N : ℝ) ≤ Real.exp (-p) * (P : ℝ) := by
  let x := Real.exp (-p) * (N : ℝ) / 4
  have h4 : 2*p + 4 ≤ (p+2)^2 := by nlinarith [sq_nonneg p]
  have hsize : 16 * Real.exp p * Real.exp p ≤ (N : ℝ) := by
    calc
      _ ≤ Real.exp 4 * Real.exp p * Real.exp p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sixteen_le_exp_four (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (2*p + 4) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := (Real.exp_le_exp.mpr h4).trans hN
  have hex : Real.exp p * Real.exp (-p) = 1 := by rw [← Real.exp_add]; simp
  have he : 1 ≤ Real.exp p := Real.one_le_exp (by linarith)
  have hxp : 4 * Real.exp p ≤ x := by
    have hl := mul_le_mul_of_nonneg_right hsize (Real.exp_pos (-p)).le
    dsimp [x]
    nlinarith only [hl, congrArg (fun z : ℝ => 16 * Real.exp p * z) hex]
  let m := ⌊x⌋₊
  have hmf : (m : ℝ) ≤ x := Nat.floor_le (by linarith : 0 ≤ x)
  have hfm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm1 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  obtain ⟨P,hprime,hmP,hPm⟩ := Nat.exists_prime_lt_and_le_two_mul m hm1.ne'
  have hpl : (m : ℝ) < P := by exact_mod_cast hmP
  have hpu : (P : ℝ) ≤ 2*m := by exact_mod_cast hPm
  have hδ : 0 < Real.exp (-p) * (N : ℝ) := by dsimp [x] at hxp; linarith
  refine ⟨P, hprime, by linarith, ?_, ?_⟩
  · have hr : ((N % P : ℕ) : ℝ) < P := by exact_mod_cast Nat.mod_lt N hprime.pos
    dsimp [x] at hmf
    linarith
  · have hfrac : (N : ℝ) ≤ 8 * (P:ℝ) * Real.exp p := by
      have hx2 : x ≤ 2 * (P:ℝ) := by linarith
      dsimp [x] at hx2
      have hl := mul_le_mul_of_nonneg_right hx2 (Real.exp_pos p).le
      nlinarith only [hl, congrArg (fun z : ℝ => (N:ℝ)*z) hex]
    have hcoeff : 8 ≤ Real.exp ((p+2)^2 - 2*p) :=
      (by linarith [sixteen_le_exp_four] : (8:ℝ) ≤ Real.exp 4).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hprod := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos p).le
    have hfac : 8 * Real.exp p ≤ Real.exp ((p+2)^2 - p) := by
      rw [← Real.exp_add] at hprod
      exact (show (p + 2)^2 - 2*p+p = (p+2)^2-p by ring) ▸ hprod
    have hfinal : (N:ℝ) ≤ (P:ℝ)*Real.exp ((p+2)^2-p) := by nlinarith [mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg P)]
    have hn := mul_le_mul_of_nonneg_left hfinal (Real.exp_pos (-((p+2)^2))).le
    have heq : Real.exp (-((p+2)^2)) * Real.exp ((p+2)^2-p) = Real.exp (-p) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_left_comm, heq, mul_comm] at hn
    simpa only [mul_comm] using hn
end Erdos142Lifting

open Erdos142Lifting Real MvPolynomial Set
open scoped NNReal BigOperators
theorem R1Mean.prime_block : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x a N f hx ha hN hf hmean
  obtain ⟨P,hP,hsize,hrem,hlen⟩ := exists_prime_block_size hx (by simpa only [add_comm x 2] using hN)
  have hNpos : (0:ℝ) < N := (exp_pos _).trans_le hN
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range] at hmean
  obtain ⟨m,hm,hdense⟩ := exists_dense_block ha f hf ((le_div_iff₀ hNpos).mp hmean) hrem
  refine ⟨P,m,hP,hsize,hm,by simpa only [add_comm x 2] using hlen,?_⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun j : ℕ => f (m*P+j)),le_div_iff₀ (Nat.cast_pos.mpr hP.pos)]
  exact hdense

/-! Dense and low-mean cases for a scored positive-rank interval patch. The prime-block argument and underlying progression mathematics are due to OpenAI. Thomas Fredrickson with Codex supplied the port and registry specialization. -/
open Real MvPolynomial Set
open scoped NNReal BigOperators
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∀ (r : ℕ) (U : ℝ) (g : ℕ → ℝ), patch r U g → ∀ (N : ℕ) (f : ℕ → ℝ) (x a : ℝ),
    exp (-x) ≤ 𝔼 i : Fin N, (f i.val-a)*g i.val →
    a+exp (-(x+1)) ≤ 𝔼 i : Fin N, f i.val ∨ exp (-x)/2 ≤ 𝔼 i : Fin N, (f i.val-(𝔼 j : Fin N, f j.val))*g i.val

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let ok := fun (N : ℕ) (f : ℕ → ℝ) =>
    (∀ i < N, f i ∈ Icc 0 1) ∧
    ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0
  let result := fun (N : ℕ) (f : ℕ → ℝ) (x b : ℝ) (D : ℕ) =>
    ∃ (d M u v : ℕ) (g : ℕ → ℝ), patch d (x-d) g ∧ d ≤ D ∧
      0 < v ∧ (∀ i < M, u+v*i < N) ∧ exp (-x)*N ≤ M ∧
      exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ E : ℕ, 3 ≤ E ∧
  ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → exp (-x) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N f, Nat.Prime N → exp x ≤ N → ok N f → a ≤ 𝔼 i : Fin N, f i.val →
      result N f x b D) →
    ∀ (N : ℕ) f, exp ((2+x)^E) ≤ N → ok N f → ∀ r g, 0 < r → patch r (x-r) g →
      exp (-x) ≤ 𝔼 i : Fin N, (f i.val-a)*g i.val →
      exp (-x)/2 ≤ (𝔼 i : Fin N, (f i.val-(𝔼 j : Fin N, f j.val))*g i.val) →
      result N f ((2+x)^E) ((1-τ)^(k-1)*b) (D+(k-2)*r)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro dich lift k hk patch ok result τ hτ ht
  obtain ⟨E,hE,centered⟩ := lift k hk τ hτ ht
  refine ⟨E,by omega,?_⟩
  intro x a b D hx ha hab hb absolute N f hN hf low r g hr hg score
  rcases dich k hk r (x-r) g hg N f x a score with surplus | discrepancy
  ·
    let U := (2+x)^E
    have sq : (2+(x+1))^2 ≤ U := by
      apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ 2+x by linarith) hE)
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x by linarith),sq_nonneg x]
    have hxU : x ≤ U := by
      have he := pow_le_pow_right₀ (show 1 ≤ 2+x by linarith) (show 1 ≤ E by omega)
      exact (by linarith : x ≤ 2+x).trans (by simpa only [pow_one] using he)
    obtain ⟨P,m,hP,hPsize,hm,hPlen,hPmean⟩ := R1Mean.prime_block (x+1) a N f (by linarith) ((exp_pos _).le.trans ha)
      ((exp_le_exp.mpr sq).trans hN) (fun i hi => (hf.1 i hi).2) surplus
    let B := fun i : ℕ => f (m*P+i)
    have hins (i : ℕ) (hi : i<P) : m*P+i<N := by rw [Nat.add_mul,Nat.one_mul] at hm; omega
    have hB : ok P B := by
      refine ⟨fun i hi => hf.1 _ (hins i hi),?_⟩
      rintro ⟨u,v,hv,h⟩
      apply hf.2
      refine ⟨m*P+u,v,hv,fun j hj => ?_⟩
      rw [Nat.add_assoc]
      exact ⟨hins _ (h j hj).1,(h j hj).2⟩
    obtain ⟨d,J,y,z,jg,hj,hd,hz,hy,hJ,hval⟩ := absolute P B hP ((exp_le_exp.mpr (show x ≤ x+1 by linarith)).trans hPsize) hB hPmean
    obtain ⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,hL,hjg⟩ := hj
    refine ⟨d,J,m*P+y,z,jg,⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,?_,hjg⟩,by omega,hz,?_,?_,?_⟩
    · exact hL.trans (exp_le_exp.mpr (sub_le_sub_right hxU _))
    · intro i hi; rw [Nat.add_assoc]; exact hins _ (hy i hi)
    · exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg sq)) (Nat.cast_nonneg N)).trans (hPlen.trans ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (show -(x+1) ≤ -x by linarith)) (Nat.cast_nonneg P)).trans hJ))
    · apply ((exp_le_exp.mpr (neg_le_neg hxU)).trans hval).trans
      apply Finset.expect_le_expect
      intro i _
      have hgn : 0 ≤ jg i.val := by rw [hjg]; exact tsum_nonneg (fun _ => (hφ _).1)
      have htarget : (1-τ)^(k-1)*b ≤ b := by
        exact mul_le_of_le_one_left (((exp_pos _).le.trans ha).trans hab) (pow_le_one₀ (by linarith) (by linarith))
      dsimp only [B]
      rw [Nat.add_assoc]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left htarget _) hgn
  · exact centered x a b D hx ha hab hb absolute N f hN hf r g hr hg score discrepancy

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
