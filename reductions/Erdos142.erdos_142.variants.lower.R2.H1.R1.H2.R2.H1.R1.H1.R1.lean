import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1

/-!
# Testing a relative progression-free cover at arithmetic Folkman numbers

For each palette q consider the first length L admitting a four-term-free
set that cannot be covered by q three-term-free sets. This is the arithmetic
Folkman number g(3;q) of Balogh, Liu and Sharifzadeh, arXiv:1605.03172,
Section 4. The proof needs its existence only when there is an obstruction.

H1 places the obstruction and a maximum-size four-term-free set in separated
intervals. H2 asks for a density estimate only at first obstruction lengths,
on dense sets attaining at least a quarter of the maximum size at 4L.
If L is the first obstruction to q colors, its enlarged witness has
at least r 4 L points. Hence H2 gives q² r₄(L) ≤ K L at that length.
Subadditivity then gives q² r₄(N) ≤ 2 K N for every N at least L.

Credit: @kaleidoKurt.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1

open Erdos142 Filter

private lemma singleton_palette {q L : ℕ} (hq : L ≤ q) {X : Finset ℕ}
    (hX : X ⊆ Finset.Icc 1 L) :
    ∃ B : Fin q → Finset ℕ, X ⊆ Finset.univ.biUnion B ∧
      ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  refine ⟨fun i => {i.val + 1}, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp (hX hx)
    exact Finset.mem_biUnion.mpr ⟨⟨x-1, by omega⟩, Finset.mem_univ _, by simp [show x-1+1=x by omega]⟩
  · intro i
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k := 3) (by decide)
    rintro ⟨a, d, hd, h⟩
    have ha := h 0 (by decide)
    have hb := h 1 (by decide)
    simp only [zero_mul, one_mul, add_zero, Finset.mem_singleton] at ha hb
    omega

private lemma window_bound {L N : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N) :
    r 4 N * L ≤ 2 * N * r 4 L := by
  have blocks (q : ℕ) : r 4 ((q + 1) * L) ≤ (q + 1) * r 4 L := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.add_one_mul ((q + 1) : ℕ) L, Nat.add_one_mul ((q + 1) : ℕ) (r 4 L)]
      exact (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le 4 _ _).trans
        (Nat.add_le_add_right ih _)
  have hcover : N ≤ (N / L + 1) * L := by
    simpa only [Nat.mul_comm L] using (Nat.lt_mul_div_succ N hL).le
  have hwidth : (N / L + 1) * L ≤ 2 * N := by
    rw [Nat.add_one_mul]
    have := Nat.div_mul_le_self N L
    omega
  have hcard := (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 hcover).trans
    (blocks (N / L))
  calc
    r 4 N * L ≤ ((N / L + 1) * r 4 L) * L := Nat.mul_le_mul_right _ hcard
    _ = ((N / L + 1) * L) * r 4 L := by ac_rfl
    _ ≤ 2 * N * r 4 L := Nat.mul_le_mul_right _ hwidth

private lemma four_windows (L : ℕ) : r 4 (4*L) ≤ 4 * r 4 L := by
  have h₁ := OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_double_le 4 L
  have h₂ := OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_double_le 4 (2*L)
  rw [show 2*(2*L)=4*L by omega] at h₂
  change r 4 (2*L) ≤ 2 * r 4 L at h₁
  change r 4 (4*L) ≤ 2 * r 4 (2*L) at h₂
  omega

/-- Every obstruction embeds in a dense four-term-free set alongside an
independent extremizer. The original points are preserved. -/
def H1 : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L →
    (X : Set ℕ).IsAPOfLengthFree 4 →
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4*L) ∧
      (Z : Set ℕ).IsAPOfLengthFree 4 ∧ r 4 L + X.card ≤ Z.card ∧ 4*L < Z.card^2

/-- Density of near-extremal obstructions on the first arithmetic Folkman
scale. Only one length is tested for each palette that has an obstruction. -/
def H2 : Prop :=
  let paint := fun (q : ℕ) (X : Finset ℕ) =>
    ∃ B : Fin q → Finset ℕ, X ⊆ Finset.univ.biUnion B ∧
      ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3
  let bad := fun (q L : ℕ) => ∃ X : Finset ℕ,
    X ⊆ Finset.Icc 1 L ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧ ¬ paint q X
  ∃ K : ℕ, ∀ q L : ℕ, 0 < q → bad q L → (∀ j < L, ¬ bad q j) →
    ∀ Z : Finset ℕ, Z ⊆ Finset.Icc 1 (4*L) → (Z : Set ℕ).IsAPOfLengthFree 4 →
      r 4 (4*L) ≤ 4*Z.card → 4*L < Z.card^2 → ¬ paint q Z →
      q^2 * Z.card ≤ K * L

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H1 := by
  classical
  intro hpack htest
  obtain ⟨L₀, pack⟩ := Filter.eventually_atTop.mp hpack
  let paint := fun (q : ℕ) (X : Finset ℕ) =>
    ∃ B : Fin q → Finset ℕ, X ⊆ Finset.univ.biUnion B ∧
      ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3
  let bad := fun (q L : ℕ) => ∃ X : Finset ℕ,
    X ⊆ Finset.Icc 1 L ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧ ¬ paint q X
  obtain ⟨K, test⟩ := htest
  let M := L₀^2 + 8*K + 1
  refine ⟨(M:ℝ)+2, by linarith [Nat.cast_nonneg (α := ℝ) M], Filter.Eventually.of_forall ?_⟩
  intro N S hS hfree _
  have hsize : S.card ≤ N := by simpa using Finset.card_le_card hS
  have has : ∃ q : ℕ, paint q S := ⟨N, singleton_palette le_rfl hS⟩
  let p := Nat.find has
  obtain ⟨B, cov, colors⟩ := Nat.find_spec has
  have bounded : p^2*S.card ≤ M*N := by
    by_cases small : p ≤ 1
    · have hm : 1 ≤ M := by dsimp [M]; omega
      calc
        p^2*S.card ≤ 1^2*N := Nat.mul_le_mul (Nat.pow_le_pow_left small 2) hsize
        _ ≤ M*N := by simpa using Nat.mul_le_mul_right N hm
    let q := p-1
    have hqp : q < p := by dsimp [q]; omega
    have hpos : 0 < q := by dsimp [q]; omega
    have no : ¬ paint q S := Nat.find_min has hqp
    have existsBad : ∃ L : ℕ, bad q L := ⟨N, S, hS, hfree, no⟩
    let L := Nat.find existsBad
    have first : bad q L := Nat.find_spec existsBad
    have earlier : ∀ j < L, ¬ bad q j := fun j hj => Nat.find_min existsBad hj
    have hLN : L ≤ N := Nat.find_min' existsBad ⟨S, hS, hfree, no⟩
    obtain ⟨X, hx, fx, nx⟩ := first
    have hql : q < L := by
      by_contra! hle
      exact nx (singleton_palette hle hx)
    by_cases hl : L₀ ≤ L
    · obtain ⟨Z, hxz, hz, fz, big, dense⟩ := pack L hl X hx fx
      have near : r 4 (4*L) ≤ 4*Z.card :=
        (four_windows L).trans (Nat.mul_le_mul_left 4 (by omega))
      have nz : ¬ paint q Z := by
        rintro ⟨A, covers, good⟩
        exact nx ⟨A, hxz.trans covers, good⟩
      have atL := test q L hpos ⟨X, hx, fx, nx⟩ earlier Z hz fz near dense nz
      have costL : q^2 * r 4 L ≤ K * L :=
        (Nat.mul_le_mul_left (q^2) (by omega : r 4 L ≤ Z.card)).trans atL
      have hL : 0 < L := by omega
      have costN : q^2*r 4 N ≤ 2*N*K := by
        apply Nat.le_of_mul_le_mul_right _ hL
        calc
          (q^2*r 4 N)*L = q^2*(r 4 N*L) := by ring
          _ ≤ q^2*(2*N*r 4 L) := Nat.mul_le_mul_left _ (window_bound hL hLN)
          _ = (2*N)*(q^2*r 4 L) := by ring
          _ ≤ (2*N)*(K*L) := Nat.mul_le_mul_left _ costL
          _ = (2*N*K)*L := by ring
      have hp : p ≤ 2*q := by dsimp [q]; omega
      have hSmax := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS hfree
      calc
        p^2*S.card ≤ (2*q)^2*r 4 N := Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) hSmax
        _ = 4*(q^2*r 4 N) := by ring
        _ ≤ 4*(2*N*K) := Nat.mul_le_mul_left 4 costN
        _ = (8*K)*N := by ring
        _ ≤ M*N := Nat.mul_le_mul_right _ (by dsimp [M]; omega)
    · have hpL : p ≤ L₀ := by dsimp [q] at hql; omega
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left hpL 2) hsize).trans
        (Nat.mul_le_mul_right _ (by dsimp [M]; omega))
  refine ⟨p, fun i => S ∩ B i, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (cov hx)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hx, hi⟩⟩
  · intro i
    refine ⟨Finset.inter_subset_left.trans hS, ?_⟩
    intro T ht hT
    exact colors i T (fun x hx => (Finset.mem_inter.mp (ht hx)).2) hT
  · calc
      (p:ℝ)^2*S.card ≤ (M:ℝ)*N := by exact_mod_cast bounded
      _ ≤ ((M:ℝ)+2)^3*N := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
        have hM : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
        nlinarith [sq_nonneg (M:ℝ), pow_nonneg hM 3]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1
