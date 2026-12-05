import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R1
import Mathlib

/-! A bounded suffix test for cubes and higher powers.

On a trajectory avoiding 1, the default output is 2. To determine a larger
output, a suffix need only contain one repetition attaining the maximum.
If all such witnesses fit in one window, the window is a finite-state
predictor over the seed alphabet. Repetition of a state then forces
arbitrarily many copies of one nonempty block, contradicting bounded output.
The two remaining questions concern cubes and powers of exponent at least
four. No bound on square witnesses is needed.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1

open Arxiv.«0912.2382»

/-- Uniform lookback at stages whose maximum repetition count is three. -/
def H1 : Prop :=
  ∀ L : List ℤ, L ≠ [] → (∀ n, (k (S L n) : ℤ) ∈ S L n) →
    (∀ n, 2 ≤ k (S L n)) → ∃ w : ℕ, ∀ n, k (S L n) = 3 →
      ∃ Y : List ℤ, Y ≠ [] ∧ 3 * Y.length ≤ w ∧
        (List.replicate 3 Y).flatten <:+ S L n

/-- Uniform lookback for a maximizing suffix at stages of exponent at least four. -/
def H2 : Prop :=
  ∀ L : List ℤ, L ≠ [] → (∀ n, (k (S L n) : ℤ) ∈ S L n) →
    (∀ n, 2 ≤ k (S L n)) → ∃ w : ℕ, ∀ n, 4 ≤ k (S L n) →
      ∃ Y : List ℤ, Y ≠ [] ∧ k (S L n) * Y.length ≤ w ∧
        (List.replicate (k (S L n)) Y).flatten <:+ S L n

lemma in_seed (L : List ℤ) (h : ∀ n, (k (S L n) : ℤ) ∈ S L n)
    (n : ℕ) : ∀ a ∈ S L n, a ∈ L := by
  induction n with
  | zero => exact fun _ ha => ha
  | succ n ih =>
    intro a ha
    simp only [S, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih a ha
    · exact ih _ (h n)

lemma transfer_suffix {A B Z : List ℤ} {w : ℕ}
    (eqw : A.reverse.take w = B.reverse.take w)
    (hz : Z <:+ A) (hlen : Z.length ≤ w) : Z <:+ B := by
  apply List.reverse_prefix.mp
  have hp : Z.reverse <+: A.reverse.take w :=
    List.prefix_take_iff.mpr ⟨List.reverse_prefix.mpr hz, by simpa using hlen⟩
  rw [eqw] at hp
  exact (List.prefix_take_iff.mp hp).1

lemma window_collision (L : List ℤ) (h : ∀ n, (k (S L n) : ℤ) ∈ S L n)
    (w : ℕ) : ∃ i p : ℕ, 0 < p ∧ (S L i).reverse.take w = (S L (i+p)).reverse.take w := by
  classical
  let A := {a : ℤ // a ∈ L.toFinset}
  let : Finite A := inferInstanceAs (Finite ↥L.toFinset)
  let W := {v : List A // v.length ≤ w}
  let : Finite W := (List.finite_length_le A w).to_subtype
  let state (n : ℕ) : W := ⟨((S L n).reverse.take w).attach.map
    (fun x => ⟨x.val, List.mem_toFinset.mpr (in_seed L h n _
      (List.mem_reverse.mp (List.mem_of_mem_take x.property)))⟩), by simp⟩
  obtain ⟨x,y,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite state
  have hw := congrArg (fun s : W => s.val.map Subtype.val) he
  simp [state, Function.comp_def] at hw
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact ⟨x, y-x, by omega, by simpa [Nat.add_sub_of_le hh.le] using hw⟩
  · exact ⟨y, x-y, by omega, by simpa [Nat.add_sub_of_le hh.le] using hw.symm⟩

lemma pump (L : List ℤ) (w : ℕ) (h : ∀ n, (k (S L n) : ℤ) ∈ S L n)
    (predict : ∀ i j, (S L i).reverse.take w = (S L j).reverse.take w →
      k (S L i) = k (S L j)) : False := by
  let state (n : ℕ) := (S L n).reverse.take w
  have advance (i j : ℕ) (he : state i = state j) (t : ℕ) :
      ∃ B : List ℤ, S L (i+t) = S L i ++ B ∧ S L (j+t) = S L j ++ B ∧
        state (i+t) = state (j+t) := by
    induction t with
    | zero => exact ⟨[], by simp, by simp, he⟩
    | succ t ih =>
      obtain ⟨B,hB,hB',hs⟩ := ih
      have hk := predict _ _ hs
      refine ⟨B ++ [(k (S L (i+t)) : ℤ)], ?_, ?_, ?_⟩
      · change S L (i+t) ++ [_] = S L i ++ (B ++ [_])
        rw [← List.append_assoc, ← hB]
        rfl
      · change S L (j+t) ++ [_] = S L j ++ (B ++ [_])
        rw [← List.append_assoc, ← hB', hk]
        rfl
      · change ((S L (i+t+1)).reverse.take w) = ((S L (j+t+1)).reverse.take w)
        change (S L (i+t)).reverse.take w = (S L (j+t)).reverse.take w at hs
        cases w with
        | zero => simp
        | succ v =>
          have hv := congrArg (List.take v) hs
          simp only [List.take_take, Nat.min_eq_left (Nat.le_succ v)] at hv
          simp [S, List.reverse_append, hk, hv]
  obtain ⟨i,p,hp,hloop⟩ := window_collision L h w
  obtain ⟨B,hB,_,_⟩ := advance i i rfl p
  have hnon : B ≠ [] := by
    intro hz
    have := congrArg List.length hB
    simp [hz, S_length] at this
    omega
  have repeat_block (r : ℕ) :
      S L (i+p*r) = S L i ++ (List.replicate r B).flatten ∧ state (i+p*r) = state i := by
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨C,hC,hC',hs⟩ := advance i (i+p*r) ih.2.symm p
      have he : B = C := List.append_cancel_left (hB.symm.trans hC)
      subst C
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ⟨by rw [hC', ih.1, List.replicate_succ']; simp [List.append_assoc],
        hs.symm.trans hloop.symm⟩
  let r := (L.map Int.natAbs).sum + 1
  have lower : r ≤ k (S L (i+p*r)) :=
    le_csSup (bddAbove_exponents _) ⟨S L i, B, hnon, (repeat_block r).1⟩
  have hm := in_seed L h (i+p*r) _ (h _)
  have upper := List.single_le_sum (fun (x : ℕ) (_ : x ∈ L.map Int.natAbs) => Nat.zero_le x) _
    (List.mem_map_of_mem (f := Int.natAbs) hm)
  simp at upper
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1.H2 := by
  intro hc hh L hL h
  by_contra hn
  have htwo (n : ℕ) : 2 ≤ k (S L n) := by
    have := one_le_k (S_ne_nil hL n)
    have hne : k (S L n) ≠ 1 := fun e => hn ⟨n,e⟩
    omega
  obtain ⟨a,ha⟩ := hc L hL h htwo
  obtain ⟨b,hb⟩ := hh L hL h htwo
  let w := max a b
  have comparison (i j : ℕ) (hw : (S L i).reverse.take w = (S L j).reverse.take w) :
      k (S L i) ≤ k (S L j) := by
    by_cases small : k (S L i) ≤ 2
    · exact small.trans (htwo j)
    obtain ⟨Y,hy,hlen,hs⟩ : ∃ Y : List ℤ, Y ≠ [] ∧ k (S L i) * Y.length ≤ w ∧
        (List.replicate (k (S L i)) Y).flatten <:+ S L i := by
      by_cases cub : k (S L i) = 3
      · obtain ⟨Y,hY,hl,hr⟩ := ha i cub
        rw [cub]
        exact ⟨Y,hY,hl.trans (le_max_left _ _),hr⟩
      · obtain ⟨Y,hY,hl,hr⟩ := hb i (by omega)
        exact ⟨Y,hY,hl.trans (le_max_right _ _),hr⟩
    obtain ⟨X,hX⟩ := transfer_suffix hw hs (by simpa using hlen)
    exact le_csSup (bddAbove_exponents _) ⟨X,Y,hy,hX.symm⟩
  exact pump L w h (fun i j e => le_antisymm (comparison i j e) (comparison j i e.symm))

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1
