import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.

/-! One-coordinate gain amplification, following OpenAI Progressions (3344da59991e).
Registry translation by Thomas Fredrickson with Codex. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Real MvPolynomial Set
open scoped NNReal BigOperators

/-- Lift a positive-rank weighted score on an arbitrary interval using a prime absolute rule. -/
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
  let ok := fun (N : ℕ) (f : ℕ → ℝ) =>
    (∀ i < N, f i ∈ Icc 0 1) ∧
    ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0
  let result := fun (N : ℕ) (f : ℕ → ℝ) (x b : ℝ) (D : ℕ) =>
    ∃ (d M u v : ℕ) (g : ℕ → ℝ), patch d (x-d) g ∧ d ≤ D ∧
      0 < v ∧ (∀ i < M, u+v*i < N) ∧ exp (-x)*N ≤ M ∧
      exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ E : ℕ, 2 ≤ E ∧
  ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → exp (-x) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N f, Nat.Prime N → exp x ≤ N → ok N f → a ≤ 𝔼 i : Fin N, f i.val →
      result N f x b D) →
    ∀ (N : ℕ) f, exp ((2+x)^E) ≤ N → ok N f → ∀ r g, 0 < r → patch r (x-r) g →
      exp (-x) ≤ 𝔼 i : Fin N, (f i.val-a)*g i.val →
      result N f ((2+x)^E) ((1-τ)^(k-1)*b) (D+(k-2)*r)

/-- An additive mean surplus selects a full prime block with enough relative length. -/
def H2 : Prop :=
  ∀ (x a : ℝ) (N : ℕ) (f : ℕ → ℝ), 2 ≤ x → 0 ≤ a →
    exp ((2+x)^2) ≤ N → (∀ i < N, f i ≤ 1) →
    a + exp (-x) ≤ 𝔼 i : Fin N, f i.val →
    ∃ P m : ℕ, Nat.Prime P ∧ exp x ≤ P ∧ (m+1)*P ≤ N ∧
      exp (-((2+x)^2))*N ≤ exp (-x)*P ∧ a ≤ 𝔼 i : Fin P, f (m*P+i.val)

theorem exists_relative_amplification_discount (s : ℕ) {H : ℝ} (hH : 1 < H) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧
      let κ := (1 - τ) ^ (s + 1)
      0 < κ ∧ κ < 1 ∧ 1 < κ * H ∧ 1 ≤ κ ^ 2 * H := by
  have hH0 : 0 < H := by linarith
  have hn : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.succ_pos s
  let τ := (H - 1) / (4 * (s + 1 : ℕ) * H)
  have ht : 0 < τ := div_pos (by linarith) (by positivity)
  have ht4 : τ ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (s + 1 : ℕ) * H)).mpr
    have hm := mul_le_mul_of_nonneg_right hn hH0.le
    nlinarith
  have ht1 : 0 < 1 - τ := by linarith
  let κ := (1 - τ) ^ (s + 1)
  have hk : 0 < κ := pow_pos ht1 _
  have hk1 : κ < 1 := pow_lt_one₀ ht1.le (by linarith) (by omega)
  have hbern := one_add_mul_le_pow (a := -τ) (by linarith : -2 ≤ -τ) (2 * (s + 1))
  have hpow : (1 + -τ) ^ (2 * (s + 1)) = κ ^ 2 := by
    rw [Nat.mul_comm, pow_mul]
    rfl
  rw [hpow] at hbern
  have heq : 4 * (s + 1 : ℕ) * H * τ = H - 1 := by
    dsimp only [τ]
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hbern hH0.le
  push_cast at hmul heq
  have hsq : 1 ≤ κ ^ 2 * H := by nlinarith
  have hkk : κ ^ 2 < κ := by nlinarith
  have hgain : 1 < κ * H := hsq.trans_lt (mul_lt_mul_of_pos_right hkk hH0)
  exact ⟨τ, ht, by linarith, hk, hk1, hgain, hsq⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro positive block k hk patch rule H hH
  let ok := fun (N : ℕ) (f : ℕ → ℝ) =>
    (∀ i < N, f i ∈ Icc 0 1) ∧
    ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0
  let result := fun (N : ℕ) (f : ℕ → ℝ) (x b : ℝ) (D : ℕ) =>
    ∃ (d M u v : ℕ) (g : ℕ → ℝ), patch d (x-d) g ∧ d ≤ D ∧
      0 < v ∧ (∀ i < M, u+v*i < N) ∧ exp (-x)*N ≤ M ∧
      exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  obtain ⟨τ,hτ,hhalf,hκ,hκ1,_,hκH⟩ := exists_relative_amplification_discount (k-2) hH
  let κ := (1-τ)^(k-1)
  have hdeg : k-2+1=k-1 := by omega
  rw [hdeg] at hκ hκ1 hκH
  obtain ⟨E,hE,lift⟩ := positive k hk τ hτ hhalf
  refine ⟨κ,E+1,hκ,hκ1,hκH,by omega,?_⟩
  intro x a G D hx ha hG hcap first second N f hp hN hf hfree hmean
  let U := (2+x)^E
  let V := (2+x)^(E+1)
  have hx0 : 0 ≤ x := by linarith
  have hU : 1 ≤ U := one_le_pow₀ (by linarith) 
  have hxU : x ≤ U := by
    have z := pow_le_pow_right₀ (show 1 ≤ 2+x by linarith) (show 1 ≤ E by omega)
    exact (by linarith : x ≤ 2+x).trans (by simpa only [pow_one] using z)
  have hUV : x+U ≤ V := by
    change x+U ≤ (2+x)^(E+1)
    rw [pow_succ]
    change x+U ≤ U*(2+x)
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) hx0]
  have ha0 := (exp_pos _).le.trans ha
  have haG : a ≤ G*a := by nlinarith [mul_nonneg (by linarith : 0 ≤ G-1) ha0]
  have hGG : G*a ≤ G^2*a := by
    nlinarith [mul_le_mul_of_nonneg_left haG (show 0 ≤ G by linarith)]
  obtain ⟨r,M,u,v,g,hpatch,hr,hv,hi,hlen,hscore⟩ := first N f hp
    ((exp_le_exp.mpr (show x ≤ V by linarith)).trans hN) hf hfree hmean
  let F := fun i : ℕ => f (u+v*i)
  have hM : exp U ≤ M := by
    calc exp U = exp (-x)*exp (x+U) := by rw [← exp_add]; ring_nf
         _ ≤ exp (-x)*(N:ℝ) := mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hUV).trans hN) (exp_pos _).le
         _ ≤ _ := hlen
  have hF : ok M F := by
    refine ⟨fun i h => hf _ (hi i h),?_⟩
    rintro ⟨u',v',hv',h⟩
    apply hfree
    refine ⟨u+v*u',v*v',Nat.mul_pos hv hv',fun j hj => ?_⟩
    have he : u+v*u'+j*(v*v') = u+v*(u'+j*v') := by ring
    rw [he]
    exact ⟨hi _ (h j hj).1,(h j hj).2⟩
  have prime : ∀ N' f', Nat.Prime N' → exp x ≤ N' → ok N' f' →
      G*a ≤ 𝔼 i : Fin N', f' i.val → result N' f' x (G^2*a) D := by
    intro N' f' hP hsize hok hmu
    exact second N' f' hP hsize hok.1 hok.2 hmu
  have localResult : result M F U (κ*(G^2*a)) (D+(k-2)*r) := by
    by_cases hpos : 0 < r
    · exact lift x (G*a) (G^2*a) D hx (ha.trans haG) hGG hcap prime M F hM hF r g hpos hpatch hscore
    have hz : r=0 := by omega
    subst r
    obtain ⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,hL,hg⟩ := hpatch
    have const (i : ℕ) : g i = φ (fun _ => 0) := by
      rw [hg i, tsum_eq_single (0 : Fin 0 → ℤ) (fun z h => (h (Subsingleton.elim _ _)).elim)]
      exact congrArg φ (Subsingleton.elim _ _)
    have hMp : 0 < M := by exact_mod_cast (show (0:ℝ)<M from (exp_pos _).trans_le hM)
    have hex : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0,hMp⟩,Finset.mem_univ _⟩
    change exp (-x) ≤ 𝔼 i : Fin M, (F i.val-G*a)*g i.val at hscore
    simp only [const] at hscore
    rw [← Finset.expect_mul,Finset.expect_sub_distrib,Finset.expect_const hex] at hscore
    have hφ' := hφ (fun _ => 0)
    have hpositive : 0 ≤ (𝔼 i : Fin M, F i.val)-G*a := by
      by_contra! hneg
      have := mul_nonpos_of_nonpos_of_nonneg hneg.le hφ'.1
      linarith [exp_pos (-x)]
    have hsurplus : G*a+exp (-x) ≤ 𝔼 i : Fin M, F i.val := by
      linarith [mul_le_mul_of_nonneg_left hφ'.2 hpositive]
    have hsq : (2+x)^2 ≤ U := pow_le_pow_right₀ (by linarith) hE
    obtain ⟨P,m,hP,hPsize,hm,hPlen,hPmean⟩ := block x (G*a) M F hx
      (ha0.trans haG) ((exp_le_exp.mpr hsq).trans hM) (fun i h => (hF.1 i h).2) hsurplus
    let B := fun i : ℕ => F (m*P+i)
    have hins (i : ℕ) (h : i<P) : m*P+i<M := by rw [Nat.add_mul,Nat.one_mul] at hm; omega
    have hB : ok P B := by
      refine ⟨fun i h => hF.1 _ (hins i h),?_⟩
      rintro ⟨u',v',hv',h⟩
      apply hF.2
      refine ⟨m*P+u',v',hv',fun j hj => ?_⟩
      rw [Nat.add_assoc]
      exact ⟨hins _ (h j hj).1,(h j hj).2⟩
    obtain ⟨d,J,y,z,jg,hj,hd,hz,hy,hJ,hval⟩ := prime P B hP hPsize hB hPmean
    obtain ⟨w',Q',φ',L',hw',hw'i,hQ',hφ',hsup',hLip',hL',hjg⟩ := hj
    refine ⟨d,J,m*P+y,z,jg,⟨w',Q',φ',L',hw',hw'i,hQ',hφ',hsup',hLip',?_,hjg⟩,by omega,hz,?_,?_,?_⟩
    · exact hL'.trans (exp_le_exp.mpr (sub_le_sub_right hxU _))
    · intro i h; rw [Nat.add_assoc]; exact hins _ (hy i h)
    · exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hsq)) (Nat.cast_nonneg M)).trans (hPlen.trans hJ)
    · apply ((exp_le_exp.mpr (neg_le_neg hxU)).trans hval).trans
      apply Finset.expect_le_expect
      intro i _
      have hgn : 0 ≤ jg i.val := by rw [hjg]; exact tsum_nonneg (fun _ => (hφ' _).1)
      have htarget : κ*(G^2*a) ≤ G^2*a := by
        exact mul_le_of_le_one_left (ha0.trans (haG.trans hGG)) hκ1.le
      dsimp only [B]
      rw [Nat.add_assoc]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left htarget _) hgn
  obtain ⟨d,J,y,z,jg,hj,hd,hz,hy,hJ,hval⟩ := localResult
  obtain ⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,hL,hjg⟩ := hj
  have huv : U ≤ V := by linarith
  refine ⟨d,J,u+v*y,v*z,jg,⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,?_,hjg⟩,?_,Nat.mul_pos hv hz,?_,?_,?_⟩
  · exact hL.trans (exp_le_exp.mpr (sub_le_sub_right huv _))
  · have h := Nat.mul_le_mul_left (k-2) hr
    rw [← hdeg,Nat.add_mul,Nat.one_mul]
    omega
  · intro i h
    convert hi _ (hy i h) using 1
    ring
  · calc exp (-V)*(N:ℝ) ≤ exp (-(x+U))*N := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hUV)) (Nat.cast_nonneg _)
         _ = exp (-U)*(exp (-x)*N) := by rw [← mul_assoc,← exp_add]; ring_nf
         _ ≤ exp (-U)*M := mul_le_mul_of_nonneg_left hlen (exp_pos _).le
         _ ≤ _ := hJ
  · apply ((exp_le_exp.mpr (neg_le_neg huv)).trans hval).trans_eq
    apply Finset.expect_congr rfl
    intro i _
    dsimp only [F]
    rw [show u+v*(y+z*i.val)=u+v*y+(v*z)*i.val by ring, mul_assoc κ]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
