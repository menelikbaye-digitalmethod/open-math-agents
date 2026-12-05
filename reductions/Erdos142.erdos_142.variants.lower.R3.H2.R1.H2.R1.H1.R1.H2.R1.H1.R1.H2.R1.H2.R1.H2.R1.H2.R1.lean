import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Dense and low-mean cases for a scored positive-rank interval patch. The prime-block argument and underlying progression mathematics are due to OpenAI. Thomas Fredrickson with Codex supplied the port and registry specialization. -/
open Real MvPolynomial Set
open scoped NNReal BigOperators
theorem R1PrimeInput.kernel_range : ∀ d : ℕ, ∀ (P : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ),
 (∀ x, φ x ∈ Icc 0 1) → (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) →
 (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ)-P i (fun j => z (j.castLE i.isLt.le)))) ∈ Icc 0 1 := by
  classical
  intro d P φ hφ hsupport
  let res := fun (z : Fin d → ℤ) i => (z i : ℝ)-P i (fun j => z (j.castLE i.isLt.le))
  change (∑' z, φ (res z)) ∈ Icc 0 1
  by_cases hit : ∃ b, φ (res b) ≠ 0
  · obtain ⟨b,hb⟩ := hit
    have unique (c : Fin d → ℤ) (hc : φ (res c) ≠ 0) : c = b := by
      have hall (n : ℕ) : ∀ i : Fin d, i.val = n → c i = b i := by
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro i hi
          have hprefix : (fun j : Fin i.val => c (j.castLE i.isLt.le)) =
              (fun j => b (j.castLE i.isLt.le)) := by
            funext j
            exact ih j.val (hi ▸ j.isLt) _ rfl
          have heq : ((c i-b i : ℤ):ℝ) = res c i-res b i := by
            dsimp only [res]; rw [hprefix,Int.cast_sub]; ring
          have hgap : |((c i-b i:ℤ):ℝ)| < 1 := by
            rw [heq]
            exact (abs_sub _ _).trans_lt ((add_le_add (hsupport _ hc i) (hsupport _ hb i)).trans_lt (by norm_num))
          have hl : (-1:ℤ) < c i-b i := by exact_mod_cast (abs_lt.mp hgap).1
          have hr : c i-b i < (1:ℤ) := by exact_mod_cast (abs_lt.mp hgap).2
          omega
      exact funext fun i => hall i.val i rfl
    rw [tsum_eq_single b (fun c hc => by by_contra hz; exact hc (unique c hz))]
    exact hφ _
  · have zero : ∀ z, φ (res z) = 0 := by simpa using hit
    simp only [zero,tsum_zero]
    exact ⟨le_rfl,zero_le_one⟩

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (N : ℕ) (f g : ℕ → ℝ) (x a : ℝ),
    2 ≤ x → 0 ≤ a → exp ((2+(x+2))^2) ≤ (N:ℝ) →
    (∀ i < N, f i ∈ Icc (0:ℝ) 1) → (∀ i < N, g i ∈ Icc (0:ℝ) 1) →
    exp (-x) ≤ (𝔼 i : Fin N, (f i.val-a)*g i.val) →
    exp (-x)/2 ≤ (𝔼 i : Fin N, (f i.val-(𝔼 j : Fin N, f j.val))*g i.val) →
    let μ := 𝔼 j : Fin N, f j.val
    ∃ P m : ℕ, Nat.Prime P ∧ exp (x+2) ≤ P ∧ (m+1)*P ≤ N ∧
      exp (-((2+(x+2))^2))*N ≤ exp (-(x+2))*P ∧
      ∃ t ∈ Ioc (0:ℝ) 1, ∀ b ∈ ({a,μ} : Finset ℝ),
        exp (-x)/4 ≤ (𝔼 i : Fin P, (f (m*P+i.val)-b)*g (m*P+i.val)) ∧
        exp (-x)/4 ≤ (𝔼 i : Fin P, if t ≤ g (m*P+i.val) then f (m*P+i.val)-b else 0)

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
      ¬ (∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp ((x+2)^2) ∧ ∃ v : ℕ → ℝ, (∀ j < q, v j ∈ Icc 0 1) ∧ (𝔼 i : Fin N, |g i.val-v (i.val%q)|) ≤ exp (-x)/8) →
    ∀ P m : ℕ, Nat.Prime P → exp (x+2) ≤ P → (m+1)*P ≤ N →
    exp (-((2+(x+2))^2))*N ≤ exp (-(x+2))*P →
    let F := fun i : Fin P => f (m*P+i.val)
    let G := fun i : Fin P => g (m*P+i.val)
    (𝔼 i, F i) < a → ∀ t ∈ Ioc (0:ℝ) 1,
    (∀ b ∈ ({a,𝔼 j : Fin N, f j.val} : Finset ℝ),
      exp (-x)/4 ≤ (𝔼 i, (F i-b)*G i) ∧
      exp (-x)/4 ≤ (𝔼 i, if t ≤ G i then F i-b else 0)) →
      result N f ((2+x)^E) ((1-τ)^(k-1)*b) (D+(k-2)*r)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro prime lift k hk patch ok result τ hτ ht
  obtain ⟨E,hE,low⟩ := lift k hk τ hτ ht
  refine ⟨E,hE,?_⟩
  intro x a b D hx ha hab hb absolute N f hN hf r g hr hg score far corr μ c oldt hold hcut hin hout
  let U := (2+x)^E
  have sq : (2+(x+2))^2 ≤ U := by
    apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ 2+x by linarith) hE)
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x by linarith),sq_nonneg x]
  have hxU : x ≤ U := by nlinarith [sq_nonneg x]
  obtain ⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,hL,hjg⟩ := hg
  have bound (i : ℕ) (_ : i<N) : g i ∈ Icc (0:ℝ) 1 := by
    rw [hjg]
    exact R1PrimeInput.kernel_range r (fun j z => aeval (Sum.elim (fun _ => (i:ℝ)) (fun u : Fin j.val => (z u:ℝ))) (Q j)) φ hφ hsup
  obtain ⟨P,m,hP,hPsize,hm,hPlen,t,ht',signal⟩ :=
    prime N f g x a hx ((exp_pos _).le.trans ha) ((exp_le_exp.mpr sq).trans hN) hf.1 bound score corr
  by_cases hPmean : a ≤ 𝔼 i : Fin P, f (m*P+i.val)
  ·
    let B := fun i : ℕ => f (m*P+i)
    have hins (i : ℕ) (hi : i<P) : m*P+i<N := by rw [Nat.add_mul,Nat.one_mul] at hm; omega
    have hB : ok P B := by
      refine ⟨fun i hi => hf.1 _ (hins i hi),?_⟩
      rintro ⟨u,v,hv,h⟩
      apply hf.2
      refine ⟨m*P+u,v,hv,fun j hj => ?_⟩
      rw [Nat.add_assoc]
      exact ⟨hins _ (h j hj).1,(h j hj).2⟩
    obtain ⟨d,J,y,z,jg,hj,hd,hz,hy,hJ,hval⟩ := absolute P B hP ((exp_le_exp.mpr (show x ≤ x+2 by linarith)).trans hPsize) hB hPmean
    obtain ⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,hL,hjg⟩ := hj
    refine ⟨d,J,m*P+y,z,jg,⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,?_,hjg⟩,by omega,hz,?_,?_,?_⟩
    · exact hL.trans (exp_le_exp.mpr (sub_le_sub_right hxU _))
    · intro i hi; rw [Nat.add_assoc]; exact hins _ (hy i hi)
    · exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg sq)) (Nat.cast_nonneg N)).trans (hPlen.trans ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (show -(x+2) ≤ -x by linarith)) (Nat.cast_nonneg P)).trans hJ))
    · apply ((exp_le_exp.mpr (neg_le_neg hxU)).trans hval).trans
      apply Finset.expect_le_expect
      intro i _
      have hgn : 0 ≤ jg i.val := by rw [hjg]; exact tsum_nonneg (fun _ => (hφ _).1)
      have htarget : (1-τ)^(k-1)*b ≤ b := by
        exact mul_le_of_le_one_left (((exp_pos _).le.trans ha).trans hab) (pow_le_one₀ (by linarith) (by linarith))
      dsimp only [B]
      rw [Nat.add_assoc]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left htarget _) hgn
  · exact low x a b D hx ha hab hb absolute N f hN hf r g hr
      ⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,hL,hjg⟩ score far P m hP hPsize hm hPlen
      (lt_of_not_ge hPmean) t ht' signal

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
