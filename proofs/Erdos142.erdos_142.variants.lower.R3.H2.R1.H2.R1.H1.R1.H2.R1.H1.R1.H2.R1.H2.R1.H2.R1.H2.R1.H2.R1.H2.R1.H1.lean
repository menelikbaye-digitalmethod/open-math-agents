import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Dense and low-mean cases for a scored positive-rank interval patch. The prime-block argument and underlying progression mathematics are due to OpenAI. Thomas Fredrickson with Codex supplied the port and registry specialization. -/
open Real MvPolynomial Set
open scoped NNReal BigOperators
namespace DensePairLifting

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
end DensePairLifting

open DensePairLifting Real MvPolynomial Set
open scoped NNReal BigOperators
theorem DensePairLifting.prime_block : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x a N f hx ha hN hf hmean
  obtain ⟨P,hP,hsize,hrem,hlen⟩ := exists_prime_block_size hx (by simpa only [add_comm x 2] using hN)
  have hNpos : (0:ℝ) < N := (exp_pos _).trans_le hN
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range] at hmean
  obtain ⟨m,hm,hdense⟩ := exists_dense_block ha f hf ((le_div_iff₀ hNpos).mp hmean) hrem
  refine ⟨P,m,hP,hsize,hm,by simpa only [add_comm x 2] using hlen,?_⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun j : ℕ => f (m*P+j)),le_div_iff₀ (Nat.cast_pos.mpr hP.pos)]
  exact hdense


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k hk patch ok result E hE x a b D hx ha hab hb absolute N f hN hf elevated
  obtain ⟨y,M,u,q,hy,hq,hinside,hM,hmean⟩ := elevated
  let U := (2+x)^E
  let F (n : ℕ) := f (u+q*n)
  have hsize : exp ((2+y)^2) ≤ (M:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hN (exp_pos ((2+y)^2-U)).le
    change exp ((2+y)^2-U)*exp U ≤ _ at h
    rw [← exp_add,sub_add_cancel] at h
    exact h.trans hM
  obtain ⟨P,m,hP,hbig,hblock,hlen,hm⟩ := DensePairLifting.prime_block y a M F
    (hx.trans hy) ((exp_pos _).le.trans ha) hsize (fun i hi => (hf.1 _ (hinside i hi)).2) hmean
  let B (n : ℕ) := F (m*P+n)
  have block (i : ℕ) (hi : i<P) : m*P+i<M := by
    rw [Nat.add_mul,Nat.one_mul] at hblock; omega
  have hB : ok P B := by
    refine ⟨fun i hi => hf.1 _ (hinside _ (block i hi)),?_⟩
    rintro ⟨s,v,hv,gap⟩
    apply hf.2
    refine ⟨u+q*(m*P+s),q*v,Nat.mul_pos hq hv,fun j hj => ?_⟩
    rw [show u+q*(m*P+s)+j*(q*v)=u+q*(m*P+(s+j*v)) by ring]
    exact ⟨hinside _ (block _ (gap j hj).1),(gap j hj).2⟩
  obtain ⟨d,J,s,v,H,hH,hd,hv,hin,hJ,hval⟩ := absolute P B hP
    ((exp_le_exp.mpr hy).trans hbig) hB hm
  obtain ⟨w,T,φ,L,hmono,hwi,hT,hφ,hsup,hLip,hL,hrepr⟩ := hH
  have xU : x ≤ U := by
    have h := pow_le_pow_right₀ (show 1≤2+x by linarith) (show 1≤E by omega)
    exact (by linarith : x≤2+x).trans (by simpa [U] using h)
  refine ⟨d,J,u+q*(m*P+s),q*v,H,
    ⟨w,T,φ,L,hmono,hwi,hT,hφ,hsup,hLip,hL.trans (exp_le_exp.mpr (sub_le_sub_right xU _)),hrepr⟩,
    hd,Nat.mul_pos hq hv,?_,?_,?_⟩
  · intro j hj; rw [show u+q*(m*P+s)+q*v*j=u+q*(m*P+(s+v*j)) by ring]
    exact hinside _ (block _ (hin j hj))
  · have h := mul_le_mul_of_nonneg_left hM (exp_pos (-((2+y)^2))).le
    rw [← mul_assoc,← exp_add,show -(2+y)^2+((2+y)^2-(2+x)^E) = -U by dsimp [U]; ring] at h
    exact h.trans (hlen.trans ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hy))
      (Nat.cast_nonneg P)).trans hJ))
  · apply ((exp_le_exp.mpr (neg_le_neg xU)).trans hval).trans_eq
    apply Finset.expect_congr rfl
    intro j _
    dsimp only [B,F]
    rw [show u+q*(m*P+(s+v*j.val))=u+q*(m*P+s)+q*v*j.val by ring]
