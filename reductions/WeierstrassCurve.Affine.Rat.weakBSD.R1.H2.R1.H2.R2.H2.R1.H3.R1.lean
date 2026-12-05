import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Order.KonigLemma
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-! Kőnig's lemma upgrades finite-depth division into a coherent Tate-module element. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1.H3
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H3_R1

lemma finite_division_fiber {G : Type*} [AddCommGroup G] {p : ℕ}
    (hfin : Finite {a : G // p • a = 0}) (x : G) : Finite {a : G // p • a = x} := by
  by_cases h : Nonempty {a : G // p • a = x}
  · obtain ⟨a, ha⟩ := h
    let _ : Finite {a : G // p • a = 0} := hfin
    let f (b : {b : G // p • b = x}) : {b : G // p • b = 0} :=
      ⟨b - a, by rw [nsmul_sub, b.property, ha, sub_self]⟩
    refine Finite.of_injective f (fun b c hbc ↦ ?_)
    have he : (b : G) - a = (c : G) - a := congrArg (fun d : {x : G // p • x = 0} ↦ d.val) hbc
    exact Subtype.ext (sub_left_injective he)
  · let _ : IsEmpty {a : G // p • a = x} := not_nonempty_iff.mp h
    infer_instance

/-- Finite branching upgrades an arbitrarily divisible element to a coherent tower of lifts. -/
lemma compatible_division_tower {G : Type*} [AddCommGroup G] {p : ℕ} {x : G}
    (hfin : Finite {a : G // p • a = 0}) (h : ∀ n : ℕ, ∃ y : G, p ^ n • y = x) :
    ∃ f : ℕ → G, f 0 = x ∧ ∀ n, p • f (n + 1) = f n := by
  let α (n : ℕ) := {y : G // p ^ n • y = x}
  let _ : ∀ n, Nonempty (α n) := fun n ↦ by
    obtain ⟨y, hy⟩ := h n
    exact ⟨⟨y, hy⟩⟩
  let _ : Subsingleton (α 0) := ⟨fun a b ↦ Subtype.ext
    ((by simpa only [pow_zero, one_nsmul] using a.property : (a : G) = x).trans
      (by simpa only [pow_zero, one_nsmul] using b.property : (b : G) = x).symm)⟩
  let π {i j : ℕ} (hij : i ≤ j) (y : α j) : α i :=
    ⟨p ^ (j - i) • (y : G), by
      rw [smul_smul, ← pow_add, show i + (j - i) = j by omega]
      exact y.property⟩
  have hr ⦃i⦄ (a : α i) : π (Nat.le_refl i) a = a := by
    apply Subtype.ext
    change p ^ (i - i) • (a : G) = a
    simp
  have ht ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (a : α k) :
      π hij (π hjk a) = π (hij.trans hjk) a := by
    apply Subtype.ext
    change p ^ (j - i) • (p ^ (k - j) • (a : G)) = p ^ (k - i) • (a : G)
    rw [smul_smul, ← pow_add, show j - i + (k - j) = k - i by omega]
  have hb (n : ℕ) (a : α n) : {b : α (n+1) | π (Nat.le_add_right n 1) b = a}.Finite := by
    rw [Set.finite_coe_iff.symm]
    let _ : Finite {y : G // p • y = a} := finite_division_fiber hfin (a : G)
    let f (b : {b : α (n+1) // π (Nat.le_add_right n 1) b = a}) : {y : G // p • y = a} :=
      ⟨b.val.val, by
        have hπ := congrArg Subtype.val b.property
        change p ^ (n + 1 - n) • b.val.val = (a : G) at hπ
        simpa only [show n + 1 - n = 1 by omega, pow_one] using hπ⟩
    refine Finite.of_injective f (fun b c hbc ↦ ?_)
    apply Subtype.ext
    exact Subtype.ext (congrArg (fun d : {y : G // p • y = a} ↦ d.val) hbc)
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite π hr ht hb
  refine ⟨fun n ↦ (f n).val, ?_, fun n ↦ ?_⟩
  · simpa only [pow_zero, one_nsmul] using (f 0).property
  · have he := congrArg Subtype.val (hf (Nat.le_add_right n 1))
    change p ^ (n + 1 - n) • (f (n+1)).val = (f n).val at he
    simpa only [show n + 1 - n = 1 by omega, pow_one] using he

/-- Finiteness of the two-torsion in Sha, as follows from finiteness of the two-Selmer group. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Vanishing of the two-adic Tate module of Sha in the remaining analytic orders.
A Tate module element is a compatible sequence in the two-power torsion subgroups. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L →
  meromorphicOrderAt L 1 ≠ 0 → meromorphicOrderAt L 1 ≠ 1 →
  ∀ f : ℕ → E.tateShafarevich, f 0 = 0 →
    (∀ n : ℕ, (2 : ℕ) • f (n + 1) = f n) → ∀ n : ℕ, f n = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro hfin hzero E _ L hL h0 h1 x hx hx2
  by_contra! h
  obtain ⟨f, hf0, hf⟩ := compatible_division_tower (hfin E) h
  let g : ℕ → E.tateShafarevich
    | 0 => 0
    | n + 1 => f n
  have hg (n : ℕ) : (2 : ℕ) • g (n + 1) = g n := by
    cases n with
    | zero =>
      change (2 : ℕ) • f 0 = 0
      rwa [hf0]
    | succ n => exact hf n
  have H := hzero E L hL h0 h1 g rfl hg 1
  change f 0 = 0 at H
  exact hx (hf0.symm.trans H)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H3_R1
