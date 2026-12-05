import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.

/-! One-dimensional patch amplification, following OpenAI Progressions, 3344da59991e. Thomas Fredrickson with Codex. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
open Real Filter MvPolynomial Set
open scoped NNReal BigOperators

/-- An initial gain on prime intervals. -/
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
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → exp x ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∃ (H : ℝ) (C : ℕ), 1 < H ∧ 1 ≤ C ∧ ∀ p ≥ (2 : ℝ), ∀ a ≥ exp (-p),
    rule ((2+p)^C) a (H*a) ⌊(2+p)^C⌋₊ Nat.Prime

/-- Doubling the gain on prime intervals with one lifting step. -/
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
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → exp x ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ H > (1:ℝ), ∃ κ : ℝ, ∃ E : ℕ, 0 < κ ∧ κ < 1 ∧ 1 ≤ κ^2*H ∧ 2 ≤ E ∧
  ∀ (x a G : ℝ) (d : ℕ), 2 ≤ x → exp (-x) ≤ a → 1 < G → G^2*a ≤ 1 →
    rule x a (G*a) d Nat.Prime → rule x (G*a) (G^2*a) d Nat.Prime →
    rule ((2+x)^E) a (κ*G^2*a) ((k-1)*d) Nat.Prime

/-- Moving a prime-interval rule to arbitrary intervals by allowing a doubled mean. -/
def H3 : Prop :=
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
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → exp x ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ (x a b : ℝ) (d : ℕ), 2 ≤ x → exp (-x) ≤ a →
    rule x a b d Nat.Prime → rule ((2+x)^2) (2*a) b d (fun _ => True)

/-- Rank, cost and threshold estimates at the selected amplification level. -/
def H4 : Prop :=
  ∀ (b C E : ℕ) (H κ : ℝ), 1 ≤ b → 1 ≤ C → 2 ≤ E → 1 < H →
  0 < κ → κ < 1 → 1 ≤ κ^2*H →
  let t := 1/(4*log E)
  let β := 1-t*log 2/2
  ∃ B D T : ℝ, 0 < B ∧ 0 < D ∧ 2 ≤ T ∧ ∀ p > T,
    let j := ⌊t*log p⌋₊
    ∃ x G : ℕ → ℝ, x 0 = (2+p)^C ∧ G 0 = H ∧
      (∀ i, x (i+1) = (2+x i)^E ∧ G (i+1) = κ*G i^2) ∧
      (∀ i, p ≤ x i ∧ 1 < G i ∧ 1 ≤ κ^2*G i) ∧
      G j^2*exp (-p) ≤ 1 ∧ (κ*H)^(2^j) ≤ G j ∧
      (∀ d ≤ b^j * ⌊(2+p)^C⌋₊, log ((d:ℝ)+1) ≤ B*log (2+p)) ∧
      let U := (2+x j)^2
      1 ≤ U ∧ log U ≤ D*p^(1/4:ℝ)*log (2+p) ∧
      ∀ N : ℕ, 1 < N → p^β+log 2 ≤ log (log N) → exp U ≤ N

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro seed lift extend bounds k hk patch
  obtain ⟨H,C,hH,hC,hs⟩ := seed k hk
  obtain ⟨κ,E,hκ,hκ1,hκH,hE,step⟩ := lift k hk H hH
  have hA : 1 < κ*H := by
    have h := mul_lt_mul_of_pos_right hκ1 (mul_pos hκ (by linarith : 0 < H))
    nlinarith
  obtain ⟨B,D,T,hB,hD,hT,budget⟩ := bounds (k-1) C E H κ (by omega) hC hE hH hκ hκ1 hκH
  refine ⟨κ*H,E,B,D,T,hA,by exact_mod_cast hE,hB,hD,?_⟩
  intro N S α p t β hN hsne hsub hfree hlarge hinv
  have hp : 2 < p := hT.trans_lt hlarge
  let j := ⌊t*log p⌋₊
  obtain ⟨x,G,hx0,hG0,hrec,hparams,hlow,hgain,hrank,hU,hlog,hsize⟩ := budget p hlarge
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → exp x ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  let R := fun i : ℕ => (k-1)^i * ⌊(2+p)^C⌋₊
  have hall : ∀ i : ℕ, ∀ a : ℝ, exp (-p) ≤ a → (G i)^2*a ≤ 1 →
      rule (x i) a (G i*a) (R i) Nat.Prime := by
    intro i
    induction i with
    | zero =>
      intro a ha _
      simpa only [R,pow_zero,one_mul,hx0,hG0] using hs p hp.le a ha
    | succ i ih =>
      intro a ha hl
      obtain ⟨hpx,hGi,hκGi⟩ := hparams i
      have hapos := (exp_pos (-p)).le.trans ha
      have ham : a ≤ G i*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hGi.le) hapos]
      have h1 : (G i)^2 * (G i*a) ≤ 1 := by
        have ht := mul_le_mul_of_nonneg_right hκGi (mul_nonneg (pow_nonneg (by linarith : 0 ≤ G i) 3) hapos)
        rw [(hrec i).2] at hl
        nlinarith
      have h0 := (mul_le_mul_of_nonneg_left ham (sq_nonneg (G i))).trans h1
      have hsecond := ih (G i*a) (ha.trans ham) h1
      have heq : G i*(G i*a) = (G i)^2*a := by ring
      rw [heq] at hsecond
      have hout := step (x i) a (G i) (R i) (hp.le.trans hpx)
        ((exp_le_exp.mpr (neg_le_neg hpx)).trans ha) hGi h0 (ih a ha h0) hsecond
      have hr : R (i+1) = (k-1)*R i := by dsimp [R]; rw [pow_succ]; ring
      simpa only [(hrec i).1,(hrec i).2,hr] using hout
  have hid : exp (-p) = α/2 := by
    have hmax : 2 < max 2 (log (2*N/(S.card:ℝ))) := hp
    rw [lt_max_iff] at hmax
    have hreal : 2 < log (2*N/(S.card:ℝ)) := hmax.resolve_left (lt_irrefl _)
    change exp (-max 2 (log (2*N/(S.card:ℝ)))) = ((S.card:ℝ)/N)/2
    rw [max_eq_right hreal.le, Real.exp_neg, Real.exp_log (by positivity : 0 < 2*(N:ℝ)/(S.card:ℝ))]
    field_simp
  let f := fun i : ℕ => if i+1 ∈ S then (1:ℝ) else 0
  have hfull := extend k hk (x j) (exp (-p)) (G j*exp (-p)) (R j)
    (hp.le.trans (hparams j).1) (exp_le_exp.mpr (neg_le_neg (hparams j).1)) (hall j _ le_rfl hlow)
  let U := (2+x j)^2
  have hmean : (𝔼 i : Fin N, f i.val) = α := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    change (∑ i : Fin N, f i.val) / N = (S.card:ℝ)/N
    congr 1
    rw [Fin.sum_univ_eq_sum_range]
    dsimp [f]
    rw [Finset.sum_boole]
    congr 1
    apply Finset.card_bij (fun i _ => i+1)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; omega
    · intro y hy
      have hh := Finset.mem_Icc.mp (hsub hy)
      exact ⟨y-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [Nat.sub_add_cancel hh.1] using hy⟩,by omega⟩
  obtain ⟨d,M,u,v,g,hpatch,hd,hv,hinside,hlength,hscore⟩ := hfull N f trivial
    (hsize N hN hinv) (fun i _ => by dsimp [f]; split <;> constructor <;> norm_num)
    (by rintro ⟨a,v,hv,ha⟩
        refine hfree ⟨a+1,v,hv,fun i hi => ?_⟩
        have hc := (ha i hi).2
        by_contra hn
        apply hc
        dsimp [f]
        rw [if_neg (by simpa only [Nat.add_right_comm] using hn)])
    (by rw [hmean,hid]; linarith)
  obtain ⟨w,P,φ,L,hw,hwi,hP,hφ,hsup,hLip,hL,hg⟩ := hpatch
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlen' : log (N:ℝ)-U ≤ log M := by
    have h := log_le_log (mul_pos (exp_pos _) hN') hlength
    rw [log_mul (exp_pos _).ne' hN'.ne', log_exp] at h
    linarith only [h]
  refine ⟨d,M,u,v,U,g,⟨w,P,φ,L,hw,hwi,hP,hφ,hsup,hLip,?_,hg⟩,hv,hinside,hU,hlen',hrank d hd,hlog,?_⟩
  · exact hL.trans (exp_le_exp.mpr (sub_le_self _ (Nat.cast_nonneg _)))
  · apply hscore.trans
    apply Finset.expect_le_expect
    intro i _
    have hgg : 0 ≤ g i.val := by rw [hg]; exact tsum_nonneg (fun _ => (hφ _).1)
    apply mul_le_mul_of_nonneg_right _ hgg
    apply sub_le_sub_left
    rw [hid]
    calc (κ*H)^(2^j)/2*α = (κ*H)^(2^j)*(α/2) := by ring
         _ ≤ G j*(α/2) := mul_le_mul_of_nonneg_right hgain (by dsimp [α]; positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
