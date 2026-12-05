import FormalConjectures.OEIS.«331631»

/-!
The tripling construction enumerates every positive integer exactly once.
A power of three is one modulo `10^(digits 10 s).length`, so some positive
power ends in the seed's digits. Keeping each prefix closed under dividing
multiples of three by three guarantees no repetitions.
-/

namespace OMA.Tripling

open OeisA331631

lemma exists_stop (s : ℕ) : ∃ e, StopsAt s e := by
  classical
  let d := 10 ^ (Nat.digits 10 s).length
  have hm : s ≡ s * 3 ^ d.totient [MOD d] := by
    simpa using (Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 10))).symm.mul_left s
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add (Nat.le_mul_of_pos_right _ (by positivity))).1 hm
  have hex : ∃ e, 0 < e ∧ ContainsSeed s (s * 3 ^ e) :=
    ⟨d.totient, Nat.totient_pos.2 (by positivity), by
      rw [ContainsSeed, hu, ← Nat.digits_append_digits (by decide : 0 < 10)]
      exact (List.prefix_append _ _).isInfix⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun _ hj hlt hc => Nat.find_min hex hlt ⟨hj, hc⟩⟩

noncomputable def stop (s : ℕ) := (exists_stop s).choose

lemma missing_exists (l : List ℕ) : ∃ s, 0 < s ∧ s ∉ l :=
  ⟨l.sum + 1, by omega, fun h => by have := List.le_sum_of_mem h; omega⟩

def seed (l : List ℕ) := Nat.find (missing_exists l)

lemma mem_of_lt_seed (l : List ℕ) {k : ℕ} (hk : 0 < k) (hlt : k < seed l) : k ∈ l :=
  Classical.byContradiction fun h => Nat.find_min (missing_exists l) hlt ⟨hk, h⟩

noncomputable def history : ℕ → List ℕ
  | 0 => []
  | b + 1 => history b ++ blockValues (seed (history b)) (stop (seed (history b)))

def DownClosed (l : List ℕ) := ∀ k, k * 3 ∈ l → k ∈ l

lemma peel {l : List ℕ} (hc : DownClosed l) (s : ℕ) : ∀ j, s * 3 ^ j ∈ l → s ∈ l
  | 0, h => by simpa using h
  | j + 1, h => peel hc s j (hc _ (by simpa [pow_succ, Nat.mul_assoc] using h))

lemma history_good (b : ℕ) : DownClosed (history b) ∧ (history b).Nodup := by
  induction b with
  | zero => simp [history, DownClosed]
  | succ b ih =>
    refine ⟨fun k hk => ?_, List.nodup_append.2 ⟨ih.2, ?_, ?_⟩⟩
    · rcases List.mem_append.1 hk with h | h
      · exact List.mem_append_left _ (ih.1 _ h)
      · simp only [blockValues, List.mem_map, List.mem_range] at h
        obtain ⟨j, hj, heq⟩ := h
        cases j with
        | zero =>
          have hpos : 0 < seed (history b) := (Nat.find_spec (missing_exists (history b))).1
          simp only [pow_zero, mul_one] at heq
          exact List.mem_append_left _ (mem_of_lt_seed _ (by omega) (by omega))
        | succ j =>
          rw [pow_succ, ← Nat.mul_assoc] at heq
          exact List.mem_append_right _ (by
            simp only [blockValues, List.mem_map, List.mem_range]
            exact ⟨j, by omega, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) heq⟩)
    · exact List.Nodup.map (fun i j h => Nat.pow_right_injective (by decide : 2 ≤ 3)
        (Nat.eq_of_mul_eq_mul_left (Nat.find_spec (missing_exists (history b))).1 h)) List.nodup_range
    · rintro a ha _ hb rfl
      simp only [blockValues, List.mem_map, List.mem_range] at hb
      obtain ⟨j, _, rfl⟩ := hb
      exact (Nat.find_spec (missing_exists (history b))).2 (peel ih.1 _ j ha)

lemma hist_prefix {b c : ℕ} (h : b ≤ c) : history b <+: history c := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

lemma len_ge (b : ℕ) : b ≤ (history b).length := by
  induction b with
  | zero => omega
  | succ b ih => simp only [history, List.length_append, block_values_length]; omega

noncomputable def term (n : ℕ) := (history (n + 1))[n]'(by have := len_ge (n + 1); omega)

lemma agrees (b i : ℕ) (hi : i < (history b).length) : term i = (history b)[i] := by
  rcases le_total (i + 1) b with h | h
  · exact (hist_prefix h).getElem _
  · exact ((hist_prefix h).getElem _).symm

lemma at_offset (b j : ℕ) (hj : j ≤ stop (seed (history b))) :
    term ((history b).length + j) = seed (history b) * 3 ^ j := by
  have hi : (history b).length + j < (history (b + 1)).length := by
    simp only [history, List.length_append, block_values_length]; omega
  rw [agrees (b + 1) _ hi]
  simp [history, List.getElem_append_right, blockValues]

lemma lt_seed : ∀ b, b < seed (history b)
  | 0 => (Nat.find_spec (missing_exists [])).1
  | b + 1 => by
    have ih := lt_seed b
    have hn : 0 < seed (history (b + 1)) ∧ seed (history (b + 1)) ∉ history (b + 1) :=
      Nat.find_spec (missing_exists (history (b + 1)))
    by_contra! h
    rcases (show seed (history (b + 1)) ≤ seed (history b) by omega).lt_or_eq with hlt | heq
    · exact hn.2 (List.mem_append_left _ (mem_of_lt_seed _ hn.1 hlt))
    · exact hn.2 (List.mem_append_right _ (by
        simp only [blockValues, List.mem_map, List.mem_range]
        exact ⟨0, Nat.zero_lt_succ _, by simpa using heq.symm⟩))

end OMA.Tripling

open OMA.Tripling OeisA331631 in
theorem OMA.solution : type_of% @OeisA331631.conjecture := by
  refine ⟨term, ⟨fun b => (history b).length, fun b => stop (seed (history b)), rfl, fun b => ?_⟩, ?_, ?_⟩
  · dsimp only
    have first : term (history b).length = seed (history b) := by simpa using at_offset b 0 (Nat.zero_le _)
    rw [first]
    refine ⟨⟨⟨(Nat.find_spec (missing_exists _)).1, fun i hi heq =>
        (Nat.find_spec (missing_exists _)).2 (heq ▸ agrees b i hi ▸ List.getElem_mem _)⟩,
      fun k hk => Nat.find_min' (missing_exists _) ⟨hk.1, fun hm => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        exact hk.2 i hi (agrees b i hi)⟩⟩,
      (exists_stop _).choose_spec, at_offset b, by simp [history, block_values_length, Nat.add_assoc]⟩
  · intro i j h
    let b := max i j + 1
    have hi : i < (history b).length := by have := len_ge b; omega
    have hj : j < (history b).length := by have := len_ge b; omega
    exact (history_good b).2.getElem_inj_iff.1 ((agrees b i hi).symm.trans (h.trans (agrees b j hj)))
  · intro k hk
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (mem_of_lt_seed (history k) hk (lt_seed k))
    exact ⟨i, (agrees k i hi).trans h⟩
