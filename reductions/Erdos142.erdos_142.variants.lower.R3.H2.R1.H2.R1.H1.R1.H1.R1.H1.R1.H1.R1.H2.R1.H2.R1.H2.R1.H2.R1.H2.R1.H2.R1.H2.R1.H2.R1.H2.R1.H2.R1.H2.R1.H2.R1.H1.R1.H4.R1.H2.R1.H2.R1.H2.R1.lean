import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! The large-modulus degree step of the cyclic inverse theorem: twist and untwist. In openai/math (Apache-2.0),
revision 3344da59991e, exists_mixed_primitive_correlation_large_modulus
(lean/OAI/Combinatorics/Progressions/Estimates/AxisCompression.lean) has two parts: a function f with a large
Gowers norm of order d+4 can be multiplied by a coordinate tau of a nilcharacter of degree d+3 so that f * tau has a
large norm of order d+3 (exists_mixed_primitive_gowers), and the inverse theorem of degree d+2 for f * tau is
turned back into a statement for f. Here the twists form a class that is quantified existentially, in the manner of
the test family of Thomas Fredrickson's chain, with the two laws that the argument uses: twists are bounded, and a
function that correlates with a twist correlates with a scalar chart of the same degree. H2 states the existence of
such a class together with the twisting statement. H1 is the only other ingredient: the product of two scalar
charts is a scalar chart. The scalar chart class is the one of Thomas Fredrickson with Codex; the levels above are
by core-port (queue s21) and leaf-s12. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 let A (n:ℕ+) (s:ℕ) (y:ℝ) (g:ZMod n→ℂ):=∃ (d:ℕ) (w:Fin d→ℕ) (P:(i:Fin d)→MvPolynomial (Unit⊕Fin i) ℝ)
 (b:(Fin d→ℝ)→ℝ) (L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 s)∧
 (∀ i,P i∈restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j=>w (j.castLE i.isLt.le))) m≤w i})∧
 (∀ z,b z∈Icc 0 1)∧(∀ z,b z ≠ 0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧d+log (2+L)≤y∧
 ∀ u,g u=((∑' z:Fin d→ℤ,b (fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(u.val:ℝ)) (fun j=>(z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 ∀ (n:ℕ+) (s:ℕ) (y:ℝ) (g h:ZMod n→ℂ),A n s y g→A n (s+1) y h→A n (s+1) (2*y) (fun x=>g x*h x)

def H2 : Prop :=
 let A (n:ℕ+) (s:ℕ) (y:ℝ) (g:ZMod n→ℂ):=∃ (d:ℕ) (w:Fin d→ℕ) (P:(i:Fin d)→MvPolynomial (Unit⊕Fin i) ℝ)
 (b:(Fin d→ℝ)→ℝ) (L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 s)∧
 (∀ i,P i∈restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j=>w (j.castLE i.isLt.le))) m≤w i})∧
 (∀ z,b z∈Icc 0 1)∧(∀ z,b z ≠ 0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧d+log (2+L)≤y∧
 ∀ u,g u=((∑' z:Fin d→ℤ,b (fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(u.val:ℝ)) (fun j=>(z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 let M (n:ℕ+) (D:ℕ) (f:ZMod n→ℂ):=(𝔼 h:Fin D→ZMod n,𝔼 x,∏ v:Fin D→Bool,
  (let z:=f (x+∑ i,if v i then h i else 0)
  if (∑ i,if v i then 1 else 0:ℕ)%2=0 then z else star z)).re
 let U (R:(n:ℕ+)→ℝ→(ZMod n→ℂ)→ℝ→Prop):=∃ k:ℕ,2≤k∧∀ (n:ℕ+) (p:ℝ),2≤p→∀ f:ZMod n→ℂ,(∀ x,‖f x‖≤1)→R n p f ((p+k)^k)
 let V (s:ℕ) (c:Prop):=U fun n p f y=>(c→exp y≤(n:ℝ))→exp (-p)^(2^(s+1):ℕ)≤M n (s+1) f→∃ g,A n s y g∧exp (-y)≤‖𝔼 x,f x*star (g x)‖
 let Q' (d:ℕ):=U fun n p f y=>exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→∃ (H:Finset (ZMod n)) (g:ZMod n→ZMod n→ℂ) (T:Finset (ZMod n×ZMod n×ZMod n)),exp (-y)*n≤#H∧
  (∀ h∈H,A n (d+2) y (g h)∧exp (-y)≤‖𝔼 x,f x*star (f (x+h))*star (g h x)‖)∧exp (-y)*(n:ℝ)^3≤#T∧
  ∀ t∈T,t.2.1∈H∧t.2.1-t.1∈H∧t.2.2∈H∧t.2.2-t.1∈H∧
  exp (-y)≤‖𝔼 x,star (g t.2.1 x)*g (t.2.1-t.1) (x+t.1)*g t.2.2 x*star (g (t.2.2-t.1) (x+t.1))‖
 ∃ 𝒯:(n:ℕ+)→ℕ→ℝ→Set (ZMod n→ℂ),(∀ n s y,∀ τ∈𝒯 n s y,∀ x,‖τ x‖≤1)∧
 (∀ s:ℕ,∃ K:ℕ,2≤K∧∀ (n:ℕ+) (y r:ℝ),y≤r→∀ τ∈𝒯 n (s+1) y,∀ F:ZMod n→ℂ,(∀ x,‖F x‖≤1)→exp (-r)≤‖𝔼 x,F x*τ x‖→
  ∃ g,A n (s+1) ((r+K)^K) g∧exp (-(r+K)^K)≤‖𝔼 x,F x*g x‖)∧
 ∀ d:ℕ,V (d+2) False→Q' d→U fun n p f y=>exp y≤(n:ℝ)→exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→
  ∃ τ∈𝒯 n (d+3) y,exp (-y)^(2^(d+3):ℕ)≤M n (d+3) (fun x=>f x*τ x)

theorem tri_unique (d : ℕ) (Pf : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (z z' : Fin d → ℤ)
    (hz : φ (fun i => (z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le))) ≠ 0)
    (hz' : φ (fun i => (z' i : ℝ) - Pf i (fun j => z' (j.castLE i.isLt.le))) ≠ 0) : z = z' := by
  have key : ∀ m : ℕ, ∀ i : Fin d, i.val < m → z i = z' i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      have pre : (fun j : Fin i.val => z (j.castLE i.isLt.le)) =
          (fun j : Fin i.val => z' (j.castLE i.isLt.le)) := by
        funext j
        apply ih
        have := j.isLt
        simp only [Fin.val_castLE]
        omega
      have h1 : |(z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le))| ≤ 1 / 4 := hs _ hz i
      have h2 : |(z' i : ℝ) - Pf i (fun j => z' (j.castLE i.isLt.le))| ≤ 1 / 4 := hs _ hz' i
      rw [pre] at h1
      rw [abs_le] at h1 h2
      have h3 : |((z i - z' i : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : |z i - z' i| < 1 := by exact_mod_cast h3
      have h5 := Int.abs_lt_one_iff.mp h4
      omega
  funext i
  exact key (i.val + 1) i (Nat.lt_succ_self _)

theorem tri_le_one (d : ℕ) (Pf : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (h1 : ∀ x, φ x ≤ 1)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) :
    (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le)))) ≤ 1 := by
  by_cases h : ∃ z0 : Fin d → ℤ, φ (fun i => (z0 i : ℝ) - Pf i (fun j => z0 (j.castLE i.isLt.le))) ≠ 0
  · obtain ⟨z0, hz0⟩ := h
    rw [tsum_eq_single z0]
    · exact h1 _
    · intro z hz
      by_contra hne
      exact hz (tri_unique d Pf φ hs z z0 hne hz0)
  · have h' : ∀ z0 : Fin d → ℤ,
        φ (fun i => (z0 i : ℝ) - Pf i (fun j => z0 (j.castLE i.isLt.le))) = 0 := by
      intro z0
      by_contra hne
      exact h ⟨z0, hne⟩
    simp [h']


theorem pow_add_le {x : ℝ} (hx : 1 ≤ x) {b : ℝ} (hb : 0 ≤ b) (a : ℕ) (ha : 1 ≤ a) :
    x ^ a + b ≤ (x + b) ^ a := by
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have h1 : x ^ a ≤ (x + b) ^ a := pow_le_pow_left₀ (by linarith) (by linarith) a
  have h2 : (1 : ℝ) ≤ x ^ a := one_le_pow₀ hx
  rw [pow_succ, pow_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (by linarith : (0:ℝ) ≤ x) hb)]

theorem budget3 {p : ℝ} (hp : 2 ≤ p) (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    2 * (((p + a) ^ a + b) ^ b + c) ^ c ≤
      (p + (a + b + c + a * b * c + 1 : ℕ)) ^ (a + b + c + a * b * c + 1) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 : (p + a) ^ a + b ≤ (p + a + b) ^ a := pow_add_le (by linarith) (by linarith) a (by omega)
  have h2 : ((p + a) ^ a + b) ^ b ≤ (p + a + b) ^ (a * b) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 b
  have h3 : (p + a + b) ^ (a * b) + c ≤ (p + a + b + c) ^ (a * b) :=
    pow_add_le (by linarith) (by linarith) (a * b) (by nlinarith)
  have h4 : (((p + a) ^ a + b) ^ b + c) ^ c ≤ (p + a + b + c) ^ (a * b * c) := by
    rw [pow_mul (p + a + b + c)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) c
  have h5 : (2 : ℝ) ≤ p + a + b + c := by linarith
  have h6 : 2 * (p + a + b + c) ^ (a * b * c) ≤ (p + a + b + c) ^ (a * b * c + 1) := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ p + a + b + c) (a * b * c)]
  have h7 : (p + a + b + c) ^ (a * b * c + 1) ≤
      (p + (a + b + c + a * b * c + 1 : ℕ)) ^ (a * b * c + 1) := by
    apply pow_le_pow_left₀ (by linarith)
    push_cast
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ b)) (by linarith : (0:ℝ) ≤ c)]
  have h8 : (p + (a + b + c + a * b * c + 1 : ℕ)) ^ (a * b * c + 1) ≤
      (p + (a + b + c + a * b * c + 1 : ℕ)) ^ (a + b + c + a * b * c + 1) :=
    pow_le_pow_right₀ (by push_cast; nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ b)) (by linarith : (0:ℝ) ≤ c)]) (by omega)
  linarith

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro prod core
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2
  intro A M U V Q' _ _ d hV hQ
  obtain ⟨𝒯, hbdd, hunt, htw⟩ := core
  obtain ⟨kt, hkt, htw⟩ := htw d hV hQ
  obtain ⟨k0, hk0, hV⟩ := hV
  obtain ⟨K, hK, hunt⟩ := hunt (d + 2)
  refine ⟨kt + k0 + K + kt * k0 * K + 1, by omega, ?_⟩
  intro n p hp f hf
  beta_reduce
  intro hlarge hM
  have hbud := budget3 hp kt k0 K hkt hk0 hK
  set yt : ℝ := (p + kt) ^ kt with hyt
  set y1 : ℝ := (yt + k0) ^ k0 with hy1
  set y2 : ℝ := (y1 + K) ^ K with hy2
  set y' : ℝ := (p + (kt + k0 + K + kt * k0 * K + 1 : ℕ)) ^ (kt + k0 + K + kt * k0 * K + 1) with hy'
  have hkt' : (2 : ℝ) ≤ kt := by exact_mod_cast hkt
  have hk0' : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hyt2 : 2 ≤ yt := by
    have : (p + kt) ^ 1 ≤ (p + kt) ^ kt := pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_one] at this; linarith
  have hyt1 : yt ≤ y1 := by
    have : (yt + k0) ^ 1 ≤ (yt + k0) ^ k0 := pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_one] at this; linarith
  have hy12 : y1 ≤ y2 := by
    have : (y1 + K) ^ 1 ≤ (y1 + K) ^ K := pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_one] at this; linarith
  have hy2' : 2 * y2 ≤ y' := hbud
  have hy20 : 0 ≤ y2 := by linarith
  have hn : exp y' ≤ (n : ℝ) := hlarge trivial
  obtain ⟨τ, hτ, hmass⟩ := htw n p hp f hf
    ((exp_le_exp.mpr (by linarith)).trans hn) hM
  have hτb := hbdd n (d + 3) yt τ hτ
  obtain ⟨g, hgA, hgc⟩ := hV n yt hyt2 (fun x => f x * τ x)
    (fun x => by
      rw [norm_mul]
      exact (mul_le_mul (hf x) (hτb x) (norm_nonneg _) zero_le_one).trans (by norm_num))
    (fun h => h.elim) hmass
  -- g is real with values in [0,1]
  have hgreal : ∃ gr : ZMod n → ℝ, (∀ x, g x = (gr x : ℂ)) ∧ ∀ x, 0 ≤ gr x ∧ gr x ≤ 1 := by
    obtain ⟨dd, w, P, b, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hgA
    refine ⟨_, h8, fun x => ⟨tsum_nonneg fun z => (h4 _).1, ?_⟩⟩
    exact tri_le_one dd (fun i zz => aeval (Sum.elim (fun _ => (x.val:ℝ)) (fun j => (zz j : ℝ))) (P i)) b
      (fun z => (h4 z).2) h5
  obtain ⟨gr, hgr, hgr01⟩ := hgreal
  have hFb : ∀ x, ‖f x * g x‖ ≤ 1 := by
    intro x
    rw [norm_mul, hgr x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgr01 x).1]
    exact (mul_le_mul (hf x) (hgr01 x).2 (hgr01 x).1 zero_le_one).trans (by norm_num)
  have hgc' : exp (-y1) ≤ ‖𝔼 x, (f x * g x) * τ x‖ := by
    refine hgc.trans_eq ?_
    congr 1
    apply Finset.expect_congr rfl
    intro x _
    rw [hgr x, Complex.star_def, Complex.conj_ofReal]
    ring
  obtain ⟨h, hhA, hhc⟩ := hunt n yt y1 hyt1 τ hτ (fun x => f x * g x) hFb hgc'
  have hgA2 : A n (d + 2) y2 g := by
    obtain ⟨dd, w, P, b, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hgA
    exact ⟨dd, w, P, b, L, h1, h2, h3, h4, h5, h6, h7.trans hy12, h8⟩
  have hprod := prod n (d + 2) y2 g h hgA2 hhA
  have hhreal : ∀ x, star (h x) = h x := by
    obtain ⟨dd, w, P, b, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hhA
    intro x
    rw [h8 x, Complex.star_def, Complex.conj_ofReal]
  refine ⟨fun x => g x * h x, ?_, ?_⟩
  · obtain ⟨dd, w, P, b, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hprod
    exact ⟨dd, w, P, b, L, h1, h2, h3, h4, h5, h6, h7.trans hy2', h8⟩
  · refine (exp_le_exp.mpr (by linarith)).trans (hhc.trans_eq ?_)
    congr 1
    apply Finset.expect_congr rfl
    intro x _
    rw [star_mul', hhreal x, hgr x, Complex.star_def, Complex.conj_ofReal]
    ring

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
