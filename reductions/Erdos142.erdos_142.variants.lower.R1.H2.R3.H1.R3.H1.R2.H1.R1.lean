import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1

/-- Quantitative local inverse in a single regular Bohr packet.
The anchored second difference is the only part of local quadraticity used. -/
def H1 : Prop := by
  classical
  exact ∃ (C : ℝ) (K : ℕ), 2 ≤ C ∧ 1 ≤ K ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := C * Real.log (3/δ)^K
    D ≤ Real.log (p:ℝ) →
    (p:ℝ)^4*δ^8 ≤ ∑ x : ZMod p, ∑ i : ZMod p, ∑ j : ZMod p, ∑ k : ZMod p,
      f x*f (x+i)*f (x+j)*f (x+i+j)*f (x+k)*f (x+i+k)*f (x+j+k)*f (x+i+j+k) →
    ∀ χ : AddChar (AddCircle (1:ℝ)) ℂ,
    (∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ))) →
    ∃ (F : Finset (ZMod p)) (r u b : ℝ) (Q : ZMod p → AddCircle (1:ℝ)) (ξ : ZMod p → ZMod p),
      let T := fun v : ℝ => Finset.univ.filter (fun x : ZMod p => ∀ s ∈ F, ‖ZMod.toAddCircle (s*x)‖ < v)
      let B := T r
      let V := T u
      let W : Set (ZMod p) := {x | ∃ y ∈ B, ∃ t ∈ V, x = y+t}
      0 < u ∧ u ≤ r ∧ u ≤ 1/8 ∧ 0 < b ∧ b ≤ 1 ∧
      2*(max 1 F.card:ℕ)*Real.log (8/u) ≤ D ∧ 2*Real.exp (-D) ≤ b ∧
      (∀ y z : ZMod p, z ∈ W → z+z ∈ W → y ∈ W → y+z ∈ W → y+z+z ∈ W →
        Q (y+z+z)-Q (y+z)-Q (y+z)+Q y = Q (z+z)-Q z-Q z+Q 0) ∧
      (∀ t ∈ V, ((B \ B.map (Equiv.addRight t).toEmbedding).card:ℝ) +
        ((B.map (Equiv.addRight t).toEmbedding \ B).card:ℝ) ≤ b*(B.card:ℝ)/2) ∧
      b*(p:ℝ)*(B.card:ℝ) ≤
        ∑ a : ZMod p, ‖∑ x ∈ B, (f (a+x):ℂ)*χ (Q x+ZMod.toAddCircle (ξ a*x))‖

/-- Simultaneous Dirichlet approximation with a common nonzero cyclic step.
The bound controls the entire progression, not a single nonzero displacement. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Finset (ZMod p)) (u D : ℝ),
    0 < u → u ≤ 1/8 → 2*(max 1 F.card:ℕ)*Real.log (8/u) ≤ D →
    D ≤ Real.log (p:ℝ) →
    ∃ (L : ℕ) (q : ZMod p), q ≠ 0 ∧ 3 ≤ L ∧
      Real.exp (Real.log (p:ℝ)/D) ≤ (L:ℝ) ∧ L ≤ p ∧
      ∀ j ∈ Finset.range L, ∀ s ∈ F, ‖ZMod.toAddCircle (s*(j • q))‖ < u

lemma quadratic_of_second_difference {M : Type*} [AddCommGroup M]
    (u : ℕ → M) (κ : M) (L : ℕ)
    (h : ∀ n : ℕ, n + 2 < L → u (n + 2) - u (n + 1) - u (n + 1) + u n = κ) :
    ∀ n : ℕ, n < L → u n = u 0 + n • (u 1 - u 0) + (n.choose 2) • κ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [sub_eq_add_neg]
      | succ n =>
        intro hn
        have hrec := h n hn
        have e1 := ih n (by omega) (by omega)
        have e2 := ih (n+1) (by omega) (by omega)
        have hchoose : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
          simpa only [Nat.choose_one_right, Nat.add_comm] using (Nat.choose_succ_succ (n+1) 1)
        have hh : (n+1).choose 2 = n.choose 2 + n := by
          simpa only [Nat.choose_one_right, Nat.add_comm] using (Nat.choose_succ_succ n 1)
        have he : u (n+2) = κ + u (n+1) + u (n+1) - u n := by
          calc
            u (n+2) = (u (n+2) - u (n+1) - u (n+1) + u n) +
                u (n+1) + u (n+1) - u n := by abel
            _ = _ := by rw [hrec]
        change u (n+2) = u 0 + (n+2) • (u 1 - u 0) + (n+2).choose 2 • κ
        rw [he, e1, e2]
        simp only [hchoose, hh, show n + 2 = n + 1 + 1 by omega, add_nsmul, one_nsmul]
        abel

lemma packet_to_windows {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (L : ℕ) (q : G) (w : G → G → ℂ) (M : G → ℝ) (E : ℝ)
    (hshift : ∀ a : G, ∀ j ∈ Finset.range L,
      ‖(∑ x ∈ B, w a x) - ∑ x ∈ B, w a (x + j • q)‖ ≤ E)
    (hmodel : ∀ a : G, ∀ x ∈ B, ‖∑ j ∈ Finset.range L, w a (x + j • q)‖ ≤ M (a+x)) :
    (L : ℝ) * (∑ a : G, ‖∑ x ∈ B, w a x‖) ≤
      (B.card : ℝ) * (∑ A : G, M A) + (Fintype.card G : ℝ) * (L : ℝ) * E := by
  have hpart (a : G) : (L : ℝ) * ‖∑ x ∈ B, w a x‖ ≤
      (∑ x ∈ B, M (a+x)) + (L : ℝ) * E := by
    let c : ℂ := ∑ x ∈ B, w a x
    let b : ℕ → ℂ := fun j => ∑ x ∈ B, w a (x + j • q)
    change (L : ℝ) * ‖c‖ ≤ _
    calc
      (L : ℝ) * ‖c‖ = ‖∑ _j ∈ Finset.range L, c‖ := by
        simp [nsmul_eq_mul]
      _ ≤ ‖∑ j ∈ Finset.range L, b j‖ +
          ‖∑ j ∈ Finset.range L, (c - b j)‖ := by
        convert norm_add_le (∑ j ∈ Finset.range L, b j)
          (∑ j ∈ Finset.range L, (c - b j)) using 1
        rw [Finset.sum_sub_distrib, add_sub_cancel]
      _ ≤ (∑ x ∈ B, M (a+x)) + (L : ℝ) * E := by
        apply add_le_add
        · dsimp only [b]
          rw [Finset.sum_comm]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum (hmodel a))
        · exact (norm_sum_le _ _).trans <| by simpa using
            (Finset.sum_le_sum (s := Finset.range L) (hshift a))
  have hsum (x : G) : (∑ a : G, M (a+x)) = ∑ a : G, M a :=
    Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)
  calc
    _ = ∑ a : G, (L : ℝ) * ‖∑ x ∈ B, w a x‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ a : G, ((∑ x ∈ B, M (a+x)) + (L : ℝ) * E) :=
      Finset.sum_le_sum (fun a _ => hpart a)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp_rw [hsum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

lemma norm_sum_translate_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (t : G) (w : G → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖(∑ x ∈ B, w x) - ∑ x ∈ B, w (x+t)‖ ≤
      ((B \ (B.map (Equiv.addRight t).toEmbedding)).card : ℝ) +
      (((B.map (Equiv.addRight t).toEmbedding) \ B).card : ℝ) := by
  let C := B.map (Equiv.addRight t).toEmbedding
  have heq : (∑ x ∈ B, w (x+t)) = ∑ x ∈ C, w x :=
    (Finset.sum_map B (Equiv.addRight t).toEmbedding w).symm
  rw [heq]
  have hB := Finset.sum_sdiff_eq_sub (f := w) (show B ∩ C ⊆ B from Finset.inter_subset_left)
  have hC := Finset.sum_sdiff_eq_sub (f := w) (show B ∩ C ⊆ C from Finset.inter_subset_right)
  have hb : B \ (B ∩ C) = B \ C := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hc : C \ (B ∩ C) = C \ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hb] at hB
  rw [hc] at hC
  have hsub : (∑ x ∈ B, w x) - (∑ x ∈ C, w x) =
      (∑ x ∈ B \ C, w x) - ∑ x ∈ C \ B, w x := by rw [hB, hC]; abel
  rw [hsub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  all_goals exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (fun x _ => hw x))

lemma common_curvature_packet {G M : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup M] (B : Finset G) (hB : 0 ∈ B) (S : Set G) (L : ℕ) (hL : 3 ≤ L)
    (q : G) (Q : G → M)
    (hQ : ∀ y z : G, (0:G) ∈ S → z ∈ S → z+z ∈ S →
      y ∈ S → y+z ∈ S → y+z+z ∈ S →
      Q (y+z+z)-Q (y+z)-Q (y+z)+Q y = Q (z+z)-Q z-Q z+Q 0)
    (hdom : ∀ x ∈ B, ∀ j < L, x + j • q ∈ S)
    (ℓ : G → (G →+ M)) (e : AddChar M ℂ) (he : ∀ z, ‖e z‖ = 1)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (E : ℝ)
    (hshift : ∀ j ∈ Finset.range L,
      ((B \ (B.map (Equiv.addRight (j • q)).toEmbedding)).card : ℝ) +
      (((B.map (Equiv.addRight (j • q)).toEmbedding) \ B).card : ℝ) ≤ E) :
    ∃ κ : M, ∃ ψ : G → M,
      (L : ℝ) * (∑ a : G, ‖∑ x ∈ B, f (a+x) * e (Q x + ℓ a x)‖) ≤
        (B.card : ℝ) * (∑ A : G, ‖∑ j ∈ Finset.range L,
          f (A+j • q) * e (j • ψ A + j.choose 2 • κ)‖) +
        (Fintype.card G : ℝ) * (L : ℝ) * E := by
  classical
  let κ := Q (q+q) - Q q - Q q + Q 0
  have hquad (x : G) (hx : x ∈ B) (j : ℕ) (hj : j < L) :
      Q (x+j • q) = Q x + j • (Q (x+q) - Q x) + j.choose 2 • κ := by
    have hs0 : (0 : G) ∈ S := by simpa using hdom 0 hB 0 (by omega)
    have hs1 : q ∈ S := by simpa using hdom 0 hB 1 (by omega)
    have hs2 : q+q ∈ S := by simpa [two_nsmul] using hdom 0 hB 2 (by omega)
    have hh (n : ℕ) (hn : n+2 < L) :
        Q (x+(n+2) • q) - Q (x+(n+1) • q) - Q (x+(n+1) • q) + Q (x+n • q) = κ := by
      have hy0 := hdom x hx n (by omega)
      have hy1 : (x+n • q)+q ∈ S := by
        simpa [add_nsmul, add_assoc] using hdom x hx (n+1) (by omega)
      have hy2 : (x+n • q)+q+q ∈ S := by
        simpa [add_nsmul, two_nsmul, add_assoc] using hdom x hx (n+2) hn
      simpa [κ, add_nsmul, two_nsmul, add_assoc] using
        hQ (x+n • q) q hs0 hs1 hs2 hy0 hy1 hy2
    simpa using quadratic_of_second_difference (fun n => Q (x+n • q)) κ L hh j hj
  let gain (A : G) (s : M) :=
    ‖∑ j ∈ Finset.range L, f (A+j • q) * e (j • s + j.choose 2 • κ)‖
  let coeff (A x : G) := (Q (x+q) - Q x) + ℓ (A-x) q
  have hbne : B.Nonempty := ⟨0, hB⟩
  have hmax (A : G) : ∃ x ∈ B, ∀ y ∈ B, gain A (coeff A y) ≤ gain A (coeff A x) :=
    Finset.exists_max_image B _ hbne
  choose X hXB hX using hmax
  let ψ : G → M := fun A => coeff A (X A)
  refine ⟨κ, ψ, packet_to_windows B L q
      (fun a x => f (a+x) * e (Q x + ℓ a x))
      (fun A => gain A (ψ A)) E ?_ ?_⟩
  · intro a j hj
    refine (norm_sum_translate_le B (j • q) (fun x => f (a+x) * e (Q x + ℓ a x)) ?_).trans
      (hshift j hj)
    intro x
    simpa [norm_mul, he] using hf (a+x)
  · intro a x hx
    have hc : coeff (a+x) x = (Q (x+q) - Q x) + ℓ a q := by simp [coeff]
    have hsum : (∑ j ∈ Finset.range L, f (a + (x+j • q)) *
        e (Q (x+j • q) + ℓ a (x+j • q))) =
      e (Q x + ℓ a x) * ∑ j ∈ Finset.range L,
        f (a+x+j • q) * e (j • coeff (a+x) x + j.choose 2 • κ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hp : Q (x+j • q) + ℓ a (x+j • q) =
          (Q x + ℓ a x) + (j • coeff (a+x) x + j.choose 2 • κ) := by
        rw [hquad x hx j (Finset.mem_range.mp hj), hc, map_add, map_nsmul]
        simp only [nsmul_add]
        abel
      rw [hp, e.map_add_eq_mul, ← add_assoc]
      ring
    rw [hsum, norm_mul, he, one_mul]
    exact hX (a+x) x hx

lemma exists_phase : ∃ χ : AddChar (AddCircle (1:ℝ)) ℂ, ∀ x : ℝ,
    χ (x : AddCircle (1:ℝ)) = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  let realPhase (x : ℝ) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

  have realPhase_add (x y : ℝ) : realPhase (x+y) = realPhase x * realPhase y := by
    simp only [realPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

  have realPhase_period : Function.Periodic realPhase 1 := by
    intro x
    rw [realPhase_add]
    have h : realPhase 1 = 1 := by simp [realPhase]
    rw [h, mul_one]

  let addCirclePhase : AddChar (AddCircle (1 : ℝ)) ℂ := {
    toFun := realPhase_period.lift
    map_zero_eq_one' := by
      rw [← AddCircle.coe_zero 1, realPhase_period.lift_coe]
      simp [realPhase]
    map_add_eq_mul' := by
      intro x y
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      obtain ⟨y, rfl⟩ := Quotient.exists_rep y
      change realPhase_period.lift ((x : AddCircle (1 : ℝ)) + y) =
        realPhase_period.lift (x : AddCircle (1 : ℝ)) *
        realPhase_period.lift (y : AddCircle (1 : ℝ))
      rw [← AddCircle.coe_add, realPhase_period.lift_coe, realPhase_period.lift_coe,
        realPhase_period.lift_coe, realPhase_add]
    }

  have addCirclePhase_coe (x : ℝ) : addCirclePhase x = realPhase x :=
    realPhase_period.lift_coe x
  exact ⟨addCirclePhase, addCirclePhase_coe⟩

lemma norm_phase (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) (z : AddCircle (1 : ℝ)) : ‖χ z‖ = 1 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  change ‖χ (x : AddCircle (1 : ℝ))‖ = 1
  rw [hχ]
  have hx : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hx, Complex.norm_exp_ofReal_mul_I]

lemma cast_choose_two (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ)-1) / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      cases n with
      | zero => norm_num
      | succ n =>
        change ((n+2).choose 2 : ℝ) = ((n+2 : ℕ) : ℝ) * (((n+2 : ℕ) : ℝ)-1) / 2
        have hh : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
          simpa only [Nat.choose_one_right, Nat.add_comm] using (Nat.choose_succ_succ (n+1) 1)
        rw [hh, Nat.cast_add, ih (n+1) (by omega)]
        push_cast
        ring

lemma common_curvature_real_windows {p : ℕ} [Fact p.Prime]
    (B : Finset (ZMod p)) (hB : 0 ∈ B) (S : Set (ZMod p)) (L : ℕ) (hL : 3 ≤ L)
    (q : ZMod p) (Q : ZMod p → AddCircle (1 : ℝ))
    (hQ : ∀ y z : ZMod p, (0:ZMod p) ∈ S → z ∈ S → z+z ∈ S →
      y ∈ S → y+z ∈ S → y+z+z ∈ S →
      Q (y+z+z)-Q (y+z)-Q (y+z)+Q y = Q (z+z)-Q z-Q z+Q 0)
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))
    (hdom : ∀ x ∈ B, ∀ j < L, x + j • q ∈ S)
    (ξ : ZMod p → ZMod p) (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (E : ℝ)
    (hshift : ∀ j ∈ Finset.range L,
      ((B \ (B.map (Equiv.addRight (j • q)).toEmbedding)).card : ℝ) +
      (((B.map (Equiv.addRight (j • q)).toEmbedding) \ B).card : ℝ) ≤ E) :
    ∃ θ : ℝ, ∃ φ : ZMod p → ℝ,
      (L : ℝ) * (∑ a : ZMod p, ‖∑ x ∈ B,
        (f (a+x) : ℂ) * χ (Q x + ZMod.toAddCircle (ξ a * x))‖) ≤
        (B.card : ℝ) * (∑ A : ZMod p, ‖∑ j ∈ Finset.range L,
          (f (A+(j : ZMod p)*q) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((θ * ((j : ℝ)^2) + φ A * (j : ℝ) : ℝ) : ℂ))‖)
        + (p : ℝ) * (L : ℝ) * E := by
  let ℓ : ZMod p → (ZMod p →+ AddCircle (1 : ℝ)) := fun a =>
    ZMod.toAddCircle.comp {
      toFun := fun x => ξ a * x
      map_zero' := by simp
      map_add' := by intro x y; exact mul_add _ _ _ }
  obtain ⟨κ, ψ, h⟩ := common_curvature_packet B hB S L hL q Q hQ hdom ℓ χ
    (norm_phase χ hχ) (fun x => (f x : ℂ))
    (fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using hf x) E hshift
  have hrepr (z : AddCircle (1 : ℝ)) : ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = z :=
    Quotient.exists_rep z
  obtain ⟨k, hk⟩ := hrepr κ
  choose s hs using (fun A => hrepr (ψ A))
  refine ⟨k/2, fun A => s A - k/2, ?_⟩
  have hphase (A : ZMod p) (j : ℕ) :
      χ (j • ψ A + j.choose 2 • κ) =
        Complex.exp (2 * Real.pi * Complex.I * ((k/2 * (j : ℝ)^2 + (s A - k/2) * (j : ℝ) : ℝ) : ℂ)) := by
    rw [← hs A, ← hk, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_add,
      hχ]
    congr 3
    rw [nsmul_eq_mul, nsmul_eq_mul, cast_choose_two]
    ring
  simp_rw [hphase, nsmul_eq_mul, ZMod.card] at h
  exact h

/-- A shared real quadratic coefficient, exposed for a later progression-existence step. -/
lemma shared_windows : H1 → H2 →
  ∃ (C₁ : ℝ) (K : ℕ), 2 ≤ C₁ ∧ 1 ≤ K ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        C₁ * Real.log (3 / δ) ^ K ≤ Real.log (p : ℝ) →
        (p : ℝ) ^ 4 * δ ^ 8 ≤
          ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
        ∃ (L : ℕ) (q : ZMod p) (θ : ℝ) (φ : ZMod p → ℝ),
          q ≠ 0 ∧ Real.exp (Real.log (p : ℝ) / (C₁ * Real.log (3 / δ) ^ K)) ≤ (L : ℝ) ∧ L ≤ p ∧
          (p : ℝ) * (L : ℝ) * Real.exp (-C₁ * Real.log (3 / δ) ^ K) ≤
            ∑ a : ZMod p,
              ‖∑ j ∈ Finset.range L, (f (a + (j : ZMod p) * q) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((θ * ((j : ℝ) ^ 2) + φ a * (j : ℝ)) : ℝ) : ℂ))‖ := by
  intro hInverse hDirichlet
  classical
  obtain ⟨χ,hχ⟩ := exists_phase
  obtain ⟨C,K,hC,hK,hinv⟩ := hInverse
  refine ⟨C,K,hC,hK,?_⟩
  intro p hp f hf δ hδ hδ1 hD hcube
  let D := C*Real.log (3/δ)^K
  obtain ⟨F,r,u,b,Q,ξ,hu,hur,hu8,hb,hb1,hbudget,hbd,hQ,hshift,hmass⟩ :=
    hinv p f hf δ hδ hδ1 hD hcube χ hχ
  obtain ⟨L,q,hq,hL3,hL,hLp,hstep⟩ := hDirichlet p F u D hu hu8 hbudget hD
  let T := fun v : ℝ => Finset.univ.filter fun x : ZMod p => ∀ s ∈ F, ‖ZMod.toAddCircle (s*x)‖ < v
  let B := T r
  let V := T u
  let W : Set (ZMod p) := {x | ∃ y ∈ B, ∃ t ∈ V, x = y+t}
  have hB0 : 0 ∈ B := by
    have hr : 0 < r := hu.trans_le hur
    simp [B,T,hr]
  have hBV : ∀ j ∈ Finset.range L, j • q ∈ V := by
    intro j hj
    simpa [V,T] using hstep j hj
  have hB : (0:ℝ) < (B.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show B.Nonempty from ⟨0,hB0⟩)
  obtain ⟨θ,φ,hfine⟩ :=
    common_curvature_real_windows B hB0 W L hL3 q Q (fun y z _ => hQ y z) χ hχ
      (fun x hx j hj => ⟨x,hx,j • q,hBV j (Finset.mem_range.mpr hj),rfl⟩)
      ξ f hf (b*(B.card:ℝ)/2) (fun j hj => hshift _ (hBV j hj))
  refine ⟨L,q,θ,φ,hq,hL,hLp,?_⟩
  have hL0 : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hn := (mul_le_mul_of_nonneg_left hmass hL0).trans hfine
  let U := ∑ a : ZMod p, ‖∑ j ∈ Finset.range L, (f (a + (j:ZMod p)*q):ℂ) *
    Complex.exp (2*Real.pi*Complex.I*((θ*(j:ℝ)^2 + φ a*(j:ℝ) : ℝ):ℂ))‖
  rw [show -C * Real.log (3 / δ) ^ K = -D by dsimp [D]; ring]
  change (p:ℝ)*(L:ℝ)*Real.exp (-D) ≤ U
  have hpart : (p:ℝ)*(L:ℝ)*b/2 ≤ U := by
    apply le_of_mul_le_mul_left _ hB
    change (L:ℝ)*(b*(p:ℝ)*(B.card:ℝ)) ≤
      (B.card:ℝ)*U+(p:ℝ)*(L:ℝ)*(b*(B.card:ℝ)/2) at hn
    nlinarith only [hn]
  refine le_trans ?_ hpart
  have hh := mul_le_mul_of_nonneg_left hbd (mul_nonneg hp0 hL0)
  nlinarith only [hh]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2.H1 := by
  intro inverse approximation
  obtain ⟨C,K,hC,hK,hwin⟩ := shared_windows inverse approximation
  refine ⟨C,K,hC,hK,?_⟩
  intro p hp f hf δ hδ hδ1 hD hcube
  obtain ⟨L,q,θ,φ,hq,hL,hLp,hmass⟩ := hwin p f hf δ hδ hδ1 hD hcube
  exact ⟨L,q,(fun _ => θ),φ,hq,hL,hLp,hmass⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1
