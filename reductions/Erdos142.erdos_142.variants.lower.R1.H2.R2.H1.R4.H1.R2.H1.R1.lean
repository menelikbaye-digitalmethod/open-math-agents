import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R2
import Mathlib
-- Credit: @LordMike. This file is his reduction reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H1.R2.H1.R1.lean (merged upstream),
-- itself his port of reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R4.H1.R1.lean, copied with only the import,
-- namespace and node names changed onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R4.H1.R2.H1
-- (same H1/H2 text as Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H1.R2). Mathematics: openai/math @3344da5 (Apache-2.0). Ported by Grok Bot (mucoucah).

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R4.H1.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H1.R2.H1.

/-! Initial absolute rule on a box of distinct primes, cut at the cyclic test family.
The box is read through the Chinese remainder theorem as the cyclic group modulo the product,
as in openai/math (Apache-2.0), `OAI/Combinatorics/Progressions/Lattices/AbsoluteCRTWindow.lean`
and `Lattices/ScoredCRTWindowPatch.lean`.  H2 and H3 are, word for word, statements of
Thomas Fredrickson's chain for the one-dimensional rule (the hypotheses H1 of
`...R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1` and H2 of its descendant
`...H2.R1.H2.R1`), which are already stated for every modulus; H1 is the counting statement on
the box and H4 turns a chart in the cyclic coordinate into a chart in the box coordinates. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R2_H1_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal

/-- Counting on the box: a progression-free function violates one of the grid bounds. -/
def H1 : Prop :=
 ∀ k n : ℕ, 4 ≤ k → 0 < n → ∃ (ε B : ℝ) (L C : ℕ), ε ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ B ∧ 2 ≤ L ∧ ∀ p ≥ (2:ℝ),
 ∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
 (∀ i, exp ((p + 2) ^ C) ≤ N i) → ∀ [NeZero (∏ i, N i)] (f : (Fin n → ℤ) → ℝ),
 (∀ x ∈ Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (N i), f x ∈ Icc 0 1) →
 (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) →
 let a := 𝔼 x ∈ Fintype.piFinset (fun i => Finset.Ico (0 : ℤ) (N i)), f x
 exp (-p) ≤ a → ¬ ∀ (c : AddChar (ZMod (∏ i, N i)) ℂ) (t : Bool × Bool),
 let F := fun u : ZMod (∏ i, N i) => 1 + ((1 + (if t.2 then 1 else -1) *
   (if t.1 then (c u).re else (c u).im))/2) * (f (fun i => ((u.val % N i : ℕ) : ℤ)) / a - 1)
 ∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
   (∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B*p) → ∀ e : ((i : Fin j) → Fin (d i)) → Bool,
   (𝔼 z : (i : Fin j) → Fin (d i) → ZMod (∏ i, N i),
     ∏ b : (i : Fin j) → Fin (d i), if e b then F (∑ i, z i (b i)) else 1)
      ≤ ((1+ε)^k)^(∏ i, d i) + exp (-(L:ℝ))

/-- Grid consequence of the translated shift comparison (statement of the one-dimensional chain). -/
def H2 : Prop :=
 ∀ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 (∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
  ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
  cmp N s ((p+2)^C) f g → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
  T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) →
 ∀ k : ℕ, 4 ≤ k → ∀ ε ∈ Ioo (0:ℝ) 1, ∀ B ≥ (1:ℝ), ∀ L : ℕ, 2 ≤ L → ∃ D : ℕ,
 ∀ p ≥ (2:ℝ), ∀ (N : ℕ) [NeZero N], Odd N → exp ((2+p)^D) ≤ N → ∀ F : ZMod N → ℝ,
 (∀ x, F x ∈ Icc 0 (exp p)) → (∀ b : Bool, cmp N (k-2) ((2+p)^D) (fun x => if b then F x else 1) (1+ε)) →
 ∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
        (∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B*p) → ∀ e : ((i : Fin j) → Fin (d i)) → Bool,
        (𝔼 z : (i : Fin j) → Fin (d i) → ZMod N,
          ∏ b : (i : Fin j) → Fin (d i), if e b then F (∑ i, z i (b i)) else 1)
           ≤ ((1+ε)^k)^(∏ i, d i) + exp (-(L:ℝ))

/-- The cyclic test family with its laws and its charts (statement of the one-dimensional chain). -/
def H3 : Prop :=
 ∃ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 (∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
 ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
 cmp N s ((p+2)^C) f g → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
 T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) ∧ (∀ (N : ℕ) [NeZero N] s q v, T N s q v → ∀ u, 0 ≤ v u) ∧
 ∀ s : ℕ, 1 ≤ s →
  let A := fun (d : ℕ) (x : ℝ) (g : (Unit → ℕ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (2+(L:ℝ)) ≤ x ∧ ∀ t, g t = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => (t j:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) [NeZero N] q, 13 ≤ q →
 ∀ (v : ZMod N → ℝ), T N s q v → ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool),
 let φ := (fun u : ZMod N => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2)
 ∀ F : ZMod N → ℝ, exp (-q) ≤ (𝔼 u, F u*φ u*v u) →
 ∃ d g, A d ((q+2)^K) g ∧ exp (-((q+2)^K)) ≤ 𝔼 u : ZMod N, F u*g (fun _ => u.val)

/-- A chart in the cyclic coordinate becomes a chart in the box coordinates. -/
def H4 : Prop :=
 ∀ (s n : ℕ) (N : Fin n → ℕ) [NeZero (∏ i, N i)], 1 ≤ s → (∀ i, (N i).Prime) → N.Injective →
 ∀ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
   (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w → (∀ i, 1 ≤ w i ∧ w i ≤ s) →
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
   (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) →
 (∀ z, φ z ∈ Icc 0 1) → (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) → LipschitzWith L φ →
 ∀ (G : (Fin n → ℕ) → ℝ) (r : ℝ), 0 ≤ r → (∀ y, |G y| ≤ 2) → exp (r+4) ≤ (∏ i, N i : ℕ) →
 exp (-r) ≤ (𝔼 u : ZMod (∏ i, N i), G (fun i => u.val % N i) * ∑' z : Fin d → ℤ,
   φ (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ))
     (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))) →
 ∃ (w' : Fin (d+1) → ℕ) (P' : (i : Fin (d+1)) → MvPolynomial (Fin n ⊕ Fin i) ℝ)
   (φ' : (Fin (d+1) → ℝ) → ℝ) (L' : ℝ≥0), (∀ i, 1 ≤ w' i ∧ w' i ≤ s) ∧ Monotone w' ∧
 (∀ i, P' i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w' (j.castLE i.2.le)) ≤ w' i}) ∧
 (∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) ∧ (∀ x, φ' x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L' φ' ∧
 (L':ℝ) ≤ L+16*exp r ∧
 exp (-(r+3)) ≤ 𝔼 x : (i : Fin n) → Fin (N i), G (fun i => (x i : ℕ)) *
   ∑' b : Fin (d+1) → ℤ, φ' fun i => b i - aeval (Sum.elim (fun j => (x j : ℝ))
     fun j => (b (j.castLE i.2.le) : ℝ)) (P' i)

theorem pow4 {p : ℝ} (hp : 2 ≤ p) : p + 16 ≤ (p + 2) ^ 4 := by
  have h1 : 16 ≤ (p + 2) ^ 2 := by nlinarith
  have h2 : (p + 2) ^ 4 = (p + 2) ^ 2 * (p + 2) ^ 2 := by ring
  nlinarith

theorem budget {p : ℝ} (hp : 2 ≤ p) (D K : ℕ) (_hK : 2 ≤ K) :
    2 * ((2 + p) ^ D + p + 13 + 2) ^ K + 4 ≤ (p + 2) ^ ((D + 4) * K + 2) := by
  have hb : (1 : ℝ) ≤ p + 2 := by linarith
  have hA : (1 : ℝ) ≤ (p + 2) ^ D := one_le_pow₀ hb
  have h4 := pow4 hp
  have hq : (2 + p) ^ D + p + 13 + 2 ≤ (p + 2) ^ (D + 4) := by
    rw [pow_add, add_comm 2 p]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show (0 : ℝ) ≤ (p + 2) ^ 4 - 1 by linarith)]
  have hq0 : (0 : ℝ) ≤ (2 + p) ^ D + p + 13 + 2 := by positivity
  have hy : ((2 + p) ^ D + p + 13 + 2) ^ K ≤ (p + 2) ^ ((D + 4) * K) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hq0 hq K
  have hy1 : (1 : ℝ) ≤ (p + 2) ^ ((D + 4) * K) := one_le_pow₀ hb
  have h2 : (16 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
  rw [pow_add]
  nlinarith

theorem mask_mem {G : Type*} [AddGroup G] [Finite G] (c : AddChar G ℂ) (t : Bool × Bool)
    (u : G) : (1 + (if t.2 then 1 else -1) * (if t.1 then (c u).re else (c u).im)) / 2 ∈
      Icc (0 : ℝ) 1 := by
  have hn : ‖c u‖ = 1 := AddChar.norm_apply c u
  have hr := abs_le.mp ((Complex.abs_re_le_norm (c u)).trans_eq hn)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (c u)).trans_eq hn)
  rcases t with ⟨_ | _, _ | _⟩ <;> constructor <;> simp <;> linarith [hr.1, hr.2, hi.1, hi.2]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R2.H1 := by
  intro piv grid cert conv k n hk hn
  obtain ⟨T, laws, positive, charts⟩ := cert
  obtain ⟨ε, B, L, C0, hε, hB, hL, piv⟩ := piv k n hk hn
  obtain ⟨D, grid⟩ := grid T laws k hk ε hε B hB L hL
  obtain ⟨K, hK, chart⟩ := charts (k - 2) (by omega)
  refine ⟨max ((D + 4) * K + 2) C0, le_max_of_le_left (by omega), ε, hε.1, ?_⟩
  intro p a hp ha N hprime hinj hbal hsize f hf hfree hmean c
  set C := max ((D + 4) * K + 2) C0 with hCdef
  have hb : (1 : ℝ) ≤ p + 2 := by linarith
  have : NeZero (∏ i, N i) := ⟨(Finset.prod_pos fun i _ => (hprime i).pos).ne'⟩
  -- sizes
  set r : ℝ := (2 + p) ^ D with hr
  set q : ℝ := r + p + 13 with hq
  set y : ℝ := (q + 2) ^ K with hy
  have hr1 : 1 ≤ r := one_le_pow₀ (by linarith)
  have hqy : q + 2 ≤ y := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ q + 2 by linarith) (show 1 ≤ K by omega)
    simpa using h
  have hyC : 2 * y + 4 ≤ (p + 2) ^ C :=
    (budget hp D K hK).trans (pow_le_pow_right₀ hb (le_max_left _ _))
  have hCc : (p + 2) ^ C ≤ c := pow_le_pow_right₀ hb (Nat.le_succ C)
  have hy0 : 0 ≤ y := by linarith
  let i0 : Fin n := ⟨0, hn⟩
  have hQ : (N i0 : ℝ) ≤ ((∏ i, N i : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun i _ => (hprime i).pos)
      (Finset.dvd_prod_of_mem N (Finset.mem_univ i0))
  have hodd : Odd (∏ i, N i) := by
    apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    intro i _
    apply (hprime i).odd_of_ne_two
    intro h2
    have h1 := hsize i
    rw [h2] at h1
    have h3 : (1 : ℝ) ≤ (p + 2) ^ (C + 1) := one_le_pow₀ hb
    have h4 := Real.add_one_le_exp ((p + 2) ^ (C + 1))
    have h5 := Real.exp_one_gt_d9
    have h6 := Real.exp_le_exp.mpr h3
    norm_num at h1
    linarith
  -- density
  set α : ℝ := 𝔼 x ∈ Fintype.piFinset (fun i => Finset.Ico (0 : ℤ) (N i)), f x with hα
  have hαp : exp (-p) ≤ α := ha.trans hmean
  have hα0 : 0 < α := (exp_pos _).trans_le hαp
  have hne : (Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (N i)).Nonempty := by
    rw [Fintype.piFinset_nonempty]
    intro i
    exact ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast (hprime i).pos⟩⟩
  have hα1 : α ≤ 1 := Finset.expect_le hne fun x hx => (hf x hx).2
  have hbox : ∀ u : ZMod (∏ i, N i),
      (fun i => ((u.val % N i : ℕ) : ℤ)) ∈ Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (N i) := by
    intro u
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast Nat.mod_lt _ (hprime i).pos⟩
  have hnot := piv p hp N hprime hinj hbal
    (fun i => (exp_le_exp.mpr (pow_le_pow_right₀ hb
      ((le_max_right _ _).trans (Nat.le_succ C)))).trans (hsize i)) f hf hfree hαp
  -- a test with a positive score
  have key : ∃ (c0 : AddChar (ZMod (∏ i, N i)) ℂ) (t : Bool × Bool) (v : ZMod (∏ i, N i) → ℝ),
      T (∏ i, N i) (k - 2) r v ∧ exp (-r) < 𝔼 u, (f (fun i => ((u.val % N i : ℕ) : ℤ)) / α - (1 + ε)) *
        ((1 + (if t.2 then 1 else -1) * (if t.1 then (c0 u).re else (c0 u).im)) / 2) * v u := by
    by_contra hcon
    apply hnot
    intro c0 t F j hj1 hj2 dd hdd e
    have hFr : ∀ x, F x ∈ Icc 0 (exp p) := by
      intro u
      have hm := mask_mem c0 t u
      have hfu := hf _ (hbox u)
      have hfa : f (fun i => ((u.val % N i : ℕ) : ℤ)) / α ∈ Icc (0 : ℝ) (exp p) := by
        refine ⟨div_nonneg hfu.1 hα0.le, (div_le_iff₀ hα0).mpr ?_⟩
        calc f (fun i => ((u.val % N i : ℕ) : ℤ)) ≤ 1 := hfu.2
          _ = exp p * exp (-p) := by rw [← exp_add]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hαp (exp_pos _).le
      have he1 : 1 ≤ exp p := one_le_exp (by linarith)
      change 1 + _ * (f (fun i => ((u.val % N i : ℕ) : ℤ)) / α - 1) ∈ Icc 0 (exp p)
      constructor
      · nlinarith [mul_nonneg hm.1 hfa.1, hm.2, hm.1]
      · nlinarith [mul_nonneg hm.1 (sub_nonneg.mpr hfa.2),
          mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr he1)]
    refine grid p hp (∏ i, N i) hodd ?_ F hFr ?_ j hj1 hj2 dd hdd e
    · refine le_trans (exp_le_exp.mpr ?_) ((hsize i0).trans hQ)
      linarith
    · intro b v hv
      have hv0 := positive _ _ _ v hv
      cases b
      · apply le_trans _ (exp_pos _).le
        have h0 : (𝔼 x, ((if false = true then F x else 1) - (1 + ε)) * v x) ≤ 𝔼 _x : ZMod (∏ i, N i), (0 : ℝ) := by
          apply Finset.expect_le_expect
          intro x _
          have := hv0 x
          simp only [Bool.false_eq_true, if_false]
          nlinarith [hε.1]
        simpa using h0
      · by_contra hlt
        rw [not_le] at hlt
        apply hcon
        refine ⟨c0, t, v, hv, hlt.trans_le (Finset.expect_le_expect fun u _ => ?_)⟩
        have hm := mask_mem c0 t u
        have := hv0 u
        simp only [if_true]
        change (1 + _ * (f (fun i => ((u.val % N i : ℕ) : ℤ)) / α - 1) - (1 + ε)) * v u ≤ _
        have h1 : 0 ≤ ε * (1 - (1 + (if t.2 then 1 else -1) *
            (if t.1 then (c0 u).re else (c0 u).im)) / 2) := mul_nonneg hε.1.le (by linarith [hm.2])
        nlinarith
  obtain ⟨c0, t, v, hv, hsc⟩ := key
  have hvq : T (∏ i, N i) (k - 2) q v := laws.2.1 _ _ r q v (by linarith) hv
  have hscore : exp (-q) ≤ 𝔼 u, (f (fun i => ((u.val % N i : ℕ) : ℤ)) - (1 + ε) * α) *
        ((1 + (if t.2 then 1 else -1) * (if t.1 then (c0 u).re else (c0 u).im)) / 2) * v u := by
    have h1 : (𝔼 u, (f (fun i => ((u.val % N i : ℕ) : ℤ)) - (1 + ε) * α) *
        ((1 + (if t.2 then 1 else -1) * (if t.1 then (c0 u).re else (c0 u).im)) / 2) * v u) =
        α * 𝔼 u, (f (fun i => ((u.val % N i : ℕ) : ℤ)) / α - (1 + ε)) *
        ((1 + (if t.2 then 1 else -1) * (if t.1 then (c0 u).re else (c0 u).im)) / 2) * v u := by
      refine (Finset.expect_congr rfl fun u _ => ?_).trans (Finset.mul_expect _ _ _).symm
      field_simp
    rw [h1]
    calc exp (-q) ≤ exp (-p) * exp (-r) := by
          rw [← exp_add]; apply exp_le_exp.mpr; linarith
      _ ≤ α * exp (-r) := mul_le_mul_of_nonneg_right hαp (exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hsc.le hα0.le
  obtain ⟨d, g, ⟨w, P, φ, Lp, hmono, hw, hP, hφ, hsupp, hlip, hcost, hval⟩, hgain⟩ :=
    chart (∏ i, N i) q (by linarith) v hvq c0 t _ hscore
  -- the box function
  let G : (Fin n → ℕ) → ℝ := fun z =>
    if ∀ i, z i < N i then f (fun i => (z i : ℤ)) - (1 + ε) * α else 0
  have hG : ∀ z, |G z| ≤ 2 := by
    intro z
    by_cases hz : ∀ i, z i < N i
    · have hfz := hf (fun i => (z i : ℤ)) (by
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast hz i⟩)
      simp only [G, if_pos hz]
      rw [abs_le]
      constructor <;> nlinarith [hfz.1, hfz.2, hε.1, hε.2]
    · simp [G, if_neg hz]
  have hin : exp (-y) ≤ 𝔼 u : ZMod (∏ i, N i), G (fun i => u.val % N i) * ∑' z : Fin d → ℤ,
      φ (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ))
        (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i)) := by
    refine hgain.trans_eq (Finset.expect_congr rfl fun u _ => ?_)
    rw [hval]
    have : G (fun i => u.val % N i) = f (fun i => ((u.val % N i : ℕ) : ℤ)) - (1 + ε) * α := by
      simp only [G]
      rw [if_pos fun i => Nat.mod_lt _ (hprime i).pos]
    rw [this]
  obtain ⟨w', P', φ', L', hw', hmono', hP', hφ', hsupp', hlip', hL', hout⟩ :=
    conv (k - 2) n N (by omega) hprime hinj d w P φ Lp hmono hw hP hφ hsupp hlip G y hy0 hG
      (le_trans (exp_le_exp.mpr (by linarith)) ((hsize i0).trans hQ)) hin
  have hlog0 : 0 ≤ log (2 + (Lp : ℝ)) := log_nonneg (by linarith [Lp.coe_nonneg])
  refine ⟨1, one_pos, fun _ => 0, N, d + 1, w', P', φ', L', ?_, ?_, hw', hmono', hP', hφ', hsupp',
    hlip', ?_, ?_, ?_⟩
  · intro i j hj
    simpa using hj
  · intro i
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith))
  · apply Nat.le_floor
    push_cast
    linarith
  · have h1 : (1 : ℝ) + L' ≤ (2 + Lp) * exp (y + 3) := by
      have h3 : exp (y + 3) = exp y * exp 1 ^ 3 := by
        rw [← exp_nat_mul, ← exp_add]; norm_num
      have he := Real.exp_one_gt_d9
      have he3 : (8.5 : ℝ) ≤ exp 1 ^ 3 := by nlinarith [sq_nonneg (exp 1)]
      have hey : 1 ≤ exp y := one_le_exp hy0
      have hLp := Lp.coe_nonneg
      rw [h3]
      nlinarith [mul_nonneg hLp (show (0:ℝ) ≤ exp y * exp 1 ^ 3 - 1 by nlinarith)]
    have h2 : log (1 + (L' : ℝ)) ≤ log (2 + (Lp : ℝ)) + (y + 3) := by
      have := log_le_log (by linarith [L'.coe_nonneg] : (0 : ℝ) < 1 + L') h1
      rwa [log_mul (by linarith [Lp.coe_nonneg]) (exp_pos _).ne', log_exp] at this
    push_cast
    linarith
  · apply (exp_le_exp.mpr (show -c ≤ -(y + 3) by linarith)).trans
    apply hout.trans
    apply Finset.expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun b => (hφ' _).1)
    have : G (fun i => (x i : ℕ)) = f (fun i => ((x i : ℕ) : ℤ)) - (1 + ε) * α := by
      simp only [G]
      rw [if_pos fun i => (x i).isLt]
    rw [this]
    simp only [zero_add, one_mul]
    nlinarith [hε.1]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R2_H1_R1