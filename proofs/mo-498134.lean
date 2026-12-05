import OMAStatements.S_mo_498134
import Mathlib

open scoped BigOperators
open OMA.S_mo_498134

namespace OMA.S_mo_498134

private def allEven {d n : ℕ} (c : Exponent d n) : Prop :=
  ∀ i, (c.val i).val % 2 = 0

private def parity {d n : ℕ} (a : Exponent d n) : Fin d → Fin 2 :=
  fun i => ⟨(a.val i).val % 2, Nat.mod_lt _ (by decide)⟩

private theorem twice_injective (d n : ℕ) :
    Function.Injective (twice : Exponent d n → Exponent d (2 * n)) := by
  intro a b h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi := congrArg (fun c : Exponent d (2 * n) => (c.val i).val) h
  change 2 * (a.val i).val = 2 * (b.val i).val at hi
  omega

private theorem even_twice {d n : ℕ} (a : Exponent d n) : allEven (twice a) := by
  intro i
  change (2 * (a.val i).val) % 2 = 0
  omega

private theorem twice_of_even {d n : ℕ} {c : Exponent d (2 * n)} (hc : allEven c) :
    ∃ a : Exponent d n, twice a = c := by
  let half (i : Fin d) : Fin (n + 1) :=
    ⟨(c.val i).val / 2, by have h := (c.val i).isLt; omega⟩
  have hhalf (i : Fin d) : 2 * (half i).val = (c.val i).val := by
    have h := hc i
    change 2 * ((c.val i).val / 2) = (c.val i).val
    omega
  have hsum : (∑ i, (half i).val) = n := by
    have h : 2 * (∑ i, (half i).val) = 2 * n := by
      rw [Finset.mul_sum]
      calc
        (∑ i, 2 * (half i).val) = ∑ i, (c.val i).val :=
          Finset.sum_congr rfl fun i _ => hhalf i
        _ = 2 * n := c.property
    omega
  refine ⟨⟨half, hsum⟩, Subtype.ext ?_⟩
  funext i
  exact Fin.ext (hhalf i)

private theorem evenCoeff_twice {d n : ℕ} (t : Exponent d n → ℝ) (a : Exponent d n) :
    evenCoeff t (twice a) = t a := by
  classical
  have h (b : Exponent d n) : twice b = twice a ↔ b = a :=
    (twice_injective d n).eq_iff
  simp [evenCoeff, h]

private theorem parity_eq_iff {d n : ℕ} {a b : Exponent d n}
    {c : Exponent d (2 * n)} (h : addsTo a b c) : parity a = parity b ↔ allEven c := by
  constructor
  · intro hp i
    have hi := congrArg (fun p : Fin d → Fin 2 => (p i).val) hp
    change (a.val i).val % 2 = (b.val i).val % 2 at hi
    have hs := h i
    change (c.val i).val % 2 = 0
    omega
  · intro hc
    funext i
    apply Fin.ext
    change (a.val i).val % 2 = (b.val i).val % 2
    have hi := hc i
    have hs := h i
    omega

private def slice {d n : ℕ} (f : Exponent d n → ℝ)
    (p : Fin d → Fin 2) (a : Exponent d n) : ℝ :=
  if parity a = p then f a else 0

open scoped Classical in
private theorem parity_projection {d n : ℕ} (f : Exponent d n → ℝ)
    (c : Exponent d (2 * n)) :
    ∑ p : Fin d → Fin 2, squareCoeff (slice f p) c =
      if allEven c then squareCoeff f c else 0 := by
  classical
  have hreorder :
      (∑ p : Fin d → Fin 2, squareCoeff (slice f p) c) =
        ∑ a, ∑ b, ∑ p : Fin d → Fin 2,
          if addsTo a b c then slice f p a * slice f p b else 0 := by
    unfold squareCoeff
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hreorder]
  by_cases hc : allEven c
  · rw [if_pos hc]
    unfold squareCoeff
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    by_cases h : addsTo a b c
    · have hp := (parity_eq_iff h).mpr hc
      simp only [if_pos h]
      calc
        (∑ p : Fin d → Fin 2, slice f p a * slice f p b) =
            ∑ p : Fin d → Fin 2, if parity a = p then f a * f b else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpa : parity a = p <;> simp [slice, ← hp, hpa]
        _ = f a * f b := by simp
    · simp [h]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases h : addsTo a b c
    · have hp : parity a ≠ parity b := fun heq => hc ((parity_eq_iff h).mp heq)
      apply Finset.sum_eq_zero
      intro p _
      by_cases hpa : parity a = p
      · have hpb : parity b ≠ p := fun heq => hp (hpa.trans heq.symm)
        simp [slice, h, hpb]
      · simp [slice, h, hpa]
    · simp [h]

private theorem isSOS_projection {d n : ℕ} (f : Exponent d n → ℝ) :
    IsSOS (fun a => squareCoeff f (twice a)) := by
  classical
  let e := Fintype.equivFin (Fin d → Fin 2)
  refine ⟨_, fun i => slice f (e.symm i), fun c => ?_⟩
  have hs : (∑ i, squareCoeff (slice f (e.symm i)) c) =
      ∑ p : Fin d → Fin 2, squareCoeff (slice f p) c :=
    Equiv.sum_comp e.symm (fun p => squareCoeff (slice f p) c)
  rw [hs, parity_projection f c]
  by_cases hc : allEven c
  · obtain ⟨a, rfl⟩ := twice_of_even hc
    rw [if_pos hc, evenCoeff_twice]
  · rw [if_neg hc]
    unfold evenCoeff
    apply Finset.sum_eq_zero
    intro a _
    have ha : twice a ≠ c := fun heq => hc (heq ▸ even_twice a)
    exact if_neg ha

end OMA.S_mo_498134

theorem OMA.solution : type_of% @OMA.S_mo_498134.main := by
  intro d n q
  constructor
  · intro h f
    exact h (fun a => squareCoeff f (twice a)) (isSOS_projection f)
  · intro h t ⟨k, f, hf⟩
    have ht (a : Exponent d n) : t a = ∑ i, squareCoeff (f i) (twice a) := by
      rw [← evenCoeff_twice t a]
      exact hf (twice a)
    simp_rw [ht, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun i _ => h (f i)
