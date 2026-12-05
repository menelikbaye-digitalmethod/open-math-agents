import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1
import Mathlib

/-!
# Kari's expansion lemma from a chain lemma and the averaging identity

Credit: @mht77

Kari (2003) proved the Černý bound for Eulerian automata; this is a known result. This step is
the expansion lemma in the averaging argument as presented by Steinberg (The averaging trick
and the Černý conjecture, 2010, Lemma 2 for `R = Q`, `P1` the empty word).

A word `w` acts on column vectors `f : σ → ℚ` by `(w f) q = f (q w)`, and `∑ q, (w f) q` is
the pairing of the all-ones row vector with `w f`.

* `H1`: the chain lemma (Steinberg's ascending chain lemma, in dual form). For any automaton
  with `n` states and any `f`, if `∑ q, f (q w) = 0` for all words of length at most `n - 1`,
  then it vanishes for all words. No Eulerian hypothesis.
* `H2`: the averaging identity. If every state has in-degree `|α|`, then summing `|S w⁻¹|` over
  the `|α|^m` words of length `m` gives `|α|^m |S|`.

The main theorem takes `f = n [S] - |S| [Q]`, so that `∑ q, f (q w) = n (|S w⁻¹| - |S|)`.
If no word of length at most `n - 1` expands `S`, the averaging identity forces
`|S w⁻¹| = |S|` for all of them, the chain lemma extends this to every word, and a reset word
contradicts it because `S r⁻¹` is empty or everything.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1

/-- Chain lemma: a word of length at most `n - 1` detects a nonzero pairing, if any word does. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ) (f : σ → ℚ),
    (∀ w : List α, w.length ≤ Fintype.card σ - 1 → ∑ q, f (M.evalFrom q w) = 0) →
    ∀ w : List α, ∑ q, f (M.evalFrom q w) = 0

/-- Averaging identity for automata whose states all have in-degree `|α|`. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ),
    (∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    ∀ (m : ℕ) (S : Set σ),
      ∑ v : Fin m → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} =
        Fintype.card α ^ m * Nat.card S

open Classical in
theorem pairing {α σ : Type} [Fintype σ] (M : DFA α σ) (S : Set σ) (w : List α) :
    ∑ q, ((if M.evalFrom q w ∈ S then (Fintype.card σ : ℚ) else 0) - Nat.card S) =
      Fintype.card σ * ((Nat.card {q : σ // M.evalFrom q w ∈ S} : ℚ) - Nat.card S) := by
  classical
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul, add_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]
  ring

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1.H1 := by
  intro chain average α σ _ _ M sync eulerian S nonempty proper
  classical
  by_contra hcon
  push Not at hcon
  set n := Fintype.card σ
  set s := Nat.card S
  have equal (w : List α) (hw : w.length ≤ n - 1) :
      Nat.card {q : σ // M.evalFrom q w ∈ S} = s := by
    have hsum := average M eulerian w.length S
    have le (v : Fin w.length → α) :
        Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} ≤ s :=
      hcon _ (by simpa using hw)
    have hconst : ∑ _v : Fin w.length → α, s = Fintype.card α ^ w.length * s := by
      simp [Finset.card_univ]
    have all := (Finset.sum_eq_sum_iff_of_le (fun v _ => le v)).mp (hsum.trans hconst.symm)
    simpa [List.ofFn_get] using all (fun i => w.get i) (Finset.mem_univ _)
  let f : σ → ℚ := fun q => (if q ∈ S then (n : ℚ) else 0) - s
  have vanish := chain M f (fun w hw => by
    simp only [f]
    rw [pairing, equal w hw, sub_self, mul_zero])
  obtain ⟨r, z, reset⟩ := sync
  have hr := vanish r
  simp only [f, reset, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr
  have spos : 0 < s := by
    have : Nonempty S := nonempty.to_subtype
    exact Nat.card_pos
  have slt : s < n := by
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem S).mp proper
    have hs : s = Fintype.card S := Nat.card_eq_fintype_card
    rw [hs]
    exact Fintype.card_subtype_lt (p := fun q => q ∈ S) hx
  have npos : (0 : ℚ) < n := by exact_mod_cast (spos.trans slt)
  split_ifs at hr with hz
  · have : (s : ℚ) < n := by exact_mod_cast slt
    nlinarith
  · have : (0 : ℚ) < s := by exact_mod_cast spos
    nlinarith

end OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1
