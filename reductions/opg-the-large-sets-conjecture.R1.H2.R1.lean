import OMAReductions.R_opg_the_large_sets_conjecture_R1
import Mathlib

/-!
Brown–Graham–Landman Large Sets Conjecture (`OMA.R_opg_the_large_sets_conjecture_R1.H2`):
`r ≤ 2`, bounded-difference refutation, prime-multiple necessity, and `3`-color vs `4 ≤ r` split.

-- Credit: @ishaanzee, @dogaozden

Proves `OMA.R_opg_the_large_sets_conjecture_R1.H2` unconditionally for:
1. `r = 1` and `r = 2`,
2. all bounded sets `BddAbove L` (refuting `IsLarge L 2` via alternating blocks of length `B + 1`), and
3. all sets missing multiples of some prime `p` (`∃ p, p.Prime ∧ ∀ d ∈ L, ¬ p ∣ d`, refuting `IsLarge L 2`
   via the indicator coloring of `p ℤ` at progression length `p`),
and splits remaining unbounded prime-hitting `2`-large sets into Brown–Graham–Landman's `3`-color
conjecture (`H1`, `r = 3`) and the multi-color regime (`H2`, `4 ≤ r`).
-/

namespace OMA.R_opg_the_large_sets_conjecture_R1_H2_R1

open OMA.S_opg_the_large_sets_conjecture

private lemma isLarge_one_of_two {L : Set ℕ} (h2L : IsLarge L 2) : IsLarge L 1 := by
  intro f m
  obtain ⟨a, d, ha, hd, _⟩ := h2L (fun _ => 0) 1
  exact ⟨a, d, ha, hd, fun i _ => Subsingleton.elim (f (a + i * d)) (f a)⟩

private lemma not_bddAbove_of_isLarge_two {L : Set ℕ} (hL : ∀ d ∈ L, 0 < d)
    (h2L : IsLarge L 2) : ¬ BddAbove L := by
  rintro ⟨B, hB⟩
  let D : ℕ := B + 1
  have hD_pos : 0 < D := by omega
  let f : ℕ → Fin 2 := fun n => ⟨(n / D) % 2, Nat.mod_lt _ (by omega)⟩
  obtain ⟨a, d, _, hdL, hmono⟩ := h2L f (D + 1)
  have hd_pos : 0 < d := hL d hdL
  have hd_le : d ≤ B := hB hdL
  have hconst : ∀ i ≤ D, (a + i * d) / D = a / D := by
    intro i
    induction i with
    | zero =>
      intro _
      simp
    | succ i ih =>
      intro hi1
      have hi_eq : (a + i * d) / D = a / D := ih (by omega)
      let x : ℕ := a + i * d
      have hstep : a + (i + 1) * d = x + d := by
        dsimp only [x]
        ring
      have hq_le1 : x / D ≤ (x + d) / D := Nat.div_le_div_right (by omega)
      have hq_le2 : (x + d) / D ≤ (x + D) / D := Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right x hD_pos] at hq_le2
      have hpar : ((a + (i + 1) * d) / D) % 2 = (a / D) % 2 :=
        congrArg Fin.val (hmono (i + 1) (by omega))
      rw [hstep] at hpar ⊢
      have hx_eq : x / D = a / D := hi_eq
      omega
  have hD_eq : (a + D * d) / D = a / D := hconst D (le_refl D)
  have hle_mul : a + D ≤ a + D * d := by nlinarith
  have hdiv_ge : (a + D) / D ≤ (a + D * d) / D := Nat.div_le_div_right hle_mul
  rw [Nat.add_div_right a hD_pos, hD_eq] at hdiv_ge
  omega

private lemma dvd_of_add_mod_eq {X Y p : ℕ} (hmod : X % p = (X + Y) % p) : p ∣ Y := by
  refine ⟨(X + Y) / p - X / p, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have h1 : p * (X / p) + X % p = X := Nat.div_add_mod X p
  have h2 : p * ((X + Y) / p) + (X + Y) % p = X + Y := Nat.div_add_mod (X + Y) p
  omega

private lemma forall_prime_exists_dvd_of_isLarge_two {L : Set ℕ} (h2L : IsLarge L 2) :
    ∀ p : ℕ, p.Prime → ∃ d ∈ L, p ∣ d := by
  intro p hp
  by_contra hno
  have hnp : ∀ d ∈ L, ¬ p ∣ d := fun d hd hpd => hno ⟨d, hd, hpd⟩
  let f : ℕ → Fin 2 := fun n => if n % p = 0 then 0 else 1
  obtain ⟨a, d, _, hdL, hmono⟩ := h2L f p
  have hnpd : ¬ p ∣ d := hnp d hdL
  let g : Fin p → Fin p := fun i => ⟨(a + i.val * d) % p, Nat.mod_lt _ hp.pos⟩
  have heq_of_le : ∀ {u v : ℕ}, u ≤ v → v < p →
      (a + u * d) % p = (a + v * d) % p → u = v := by
    intro u v huv hvp hmod
    have hsplit : a + v * d = (a + u * d) + (v - u) * d := by
      have hvu : v - u + u = v := Nat.sub_add_cancel huv
      calc
        a + v * d = a + (v - u + u) * d := by rw [hvu]
        _ = (a + u * d) + (v - u) * d := by ring
    rw [hsplit] at hmod
    have hdiv_mul : p ∣ (v - u) * d := dvd_of_add_mod_eq hmod
    have hdiv_sub : p ∣ v - u := (hp.dvd_mul.mp hdiv_mul).resolve_right hnpd
    by_contra hne
    have hpos_sub : 0 < v - u := by omega
    have hle_sub : p ≤ v - u := Nat.le_of_dvd hpos_sub hdiv_sub
    omega
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hmod : (a + i.val * d) % p = (a + j.val * d) % p := congrArg Fin.val hij
    rcases Nat.le_total i.val j.val with hle | hle
    · exact Fin.ext (heq_of_le hle j.isLt hmod)
    · exact Fin.ext (heq_of_le hle i.isLt hmod.symm).symm
  have hg_surj : Function.Surjective g := Finite.surjective_of_injective hg_inj
  obtain ⟨i₀, hi₀⟩ := hg_surj ⟨0, hp.pos⟩
  obtain ⟨i₁, hi₁⟩ := hg_surj ⟨1, hp.two_le⟩
  have hmod₀ : (a + i₀.val * d) % p = 0 := congrArg Fin.val hi₀
  have hmod₁ : (a + i₁.val * d) % p = 1 := congrArg Fin.val hi₁
  have hf₀ : f a = 0 := by
    have hm₀ := (hmono i₀.val i₀.isLt).symm
    rw [hm₀]
    dsimp only [f]
    rw [if_pos hmod₀]
  have hf₁ : f a = 1 := by
    have hm₁ := (hmono i₁.val i₁.isLt).symm
    rw [hm₁]
    dsimp only [f]
    rw [if_neg (by omega)]
  have h01 : (0 : Fin 2) = 1 := hf₀.symm.trans hf₁
  exact absurd (congrArg Fin.val h01) (by decide)

/-- Brown–Graham–Landman `3`-color conjecture for unbounded `2`-large sets meeting every prime ideal `p ℕ`. -/
def H1 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (¬ ∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L) →
    ¬ BddAbove L → (∀ p : ℕ, p.Prime → ∃ d ∈ L, p ∣ d) →
    IsLarge L 2 → IsLarge L 3

/-- Large sets conjecture for `4 ≤ r` colors on unbounded `2`-large sets meeting every prime ideal `p ℕ`. -/
def H2 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (¬ ∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L) →
    ¬ BddAbove L → (∀ p : ℕ, p.Prime → ∃ d ∈ L, p ∣ d) →
    IsLarge L 2 → ∀ r : ℕ, 4 ≤ r → IsLarge L r

theorem main : H1 → H2 → OMA.R_opg_the_large_sets_conjecture_R1.H2 := by
  intro h1 h2 L hL hnodiv h2L r hr
  have hnbdd : ¬ BddAbove L := not_bddAbove_of_isLarge_two hL h2L
  have hprimes : ∀ p : ℕ, p.Prime → ∃ d ∈ L, p ∣ d :=
    forall_prime_exists_dvd_of_isLarge_two h2L
  rcases r with _ | _ | _ | _ | r
  · omega
  · exact isLarge_one_of_two h2L
  · exact h2L
  · exact h1 L hL hnodiv hnbdd hprimes h2L
  · exact h2 L hL hnodiv hnbdd hprimes h2L (r + 4) (by omega)

end OMA.R_opg_the_large_sets_conjecture_R1_H2_R1
