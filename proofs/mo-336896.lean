import OMAStatements.S_mo_336896

namespace OMA.RamseyGame

open OMA.S_mo_336896

private noncomputable def playAgainst (choose : SubsequenceStrategy) (n : ℕ) : Reply :=
  let offered := choose n (fun i => playAgainst choose i.val)
  ⟨offered, Classical.choose offered.property.nonempty⟩
termination_by n
decreasing_by exact i.isLt

private theorem playAgainst_legal (choose : SubsequenceStrategy) :
    LegalPlay choose (playAgainst choose) := by
  intro n
  conv =>
    arg 2
    rw [playAgainst]
  exact ⟨Set.Subset.rfl, Classical.choose_spec _⟩

private theorem replyPoints_strictMono {choose : SubsequenceStrategy} {replies : ℕ → Reply}
    (hchoose : LegalStrategy choose) (hreplies : LegalPlay choose replies) :
    StrictMono (fun n => (replies n).point) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (hchoose n (fun i => replies i.val) (fun i => hreplies i.val)).2 _ (hreplies (n+1)).2

private def tailOffer (initial : InfiniteSubsequence) : SubsequenceStrategy
  | 0, _ => initial
  | n + 1, history =>
    let last := history (Fin.last n)
    ⟨last.subsequence.val \ Set.Iic last.point,
      last.subsequence.property.sdiff (Set.finite_Iic _)⟩

private theorem tailOffer_legal (initial : InfiniteSubsequence) :
    LegalStrategy (tailOffer initial) := by
  intro n history _
  exact ⟨fun _ h => h.1, fun _ h => lt_of_not_ge h.2⟩

private theorem tailOffer_subset (initial : InfiniteSubsequence) {replies : ℕ → Reply}
    (hreplies : LegalPlay (tailOffer initial) replies) (n : ℕ) :
    (tailOffer initial n fun i => replies i.val).val ⊆ initial.val := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    exact Set.Subset.trans (fun _ h => h.1) (Set.Subset.trans (hreplies n).1 ih)

private noncomputable def indexIn (l : ℕ → ℕ+) (x : ℕ+) : ℕ := by
  classical
  exact if hx : x ∈ Set.range l then Classical.choose hx else 0

private theorem indexIn_spec (l : ℕ → ℕ+) {x : ℕ+} (hx : x ∈ Set.range l) :
    l (indexIn l x) = x := by
  classical
  simpa only [indexIn, dif_pos hx] using (Classical.choose_spec hx)

private theorem winningFromPair {T : AllowedPairs}
    (hereditary : ∀ {t s : ℕ} (l m : Fin t → ℕ+) (r : Fin s ↪o Fin t),
      0 < s → T t l m → T s (l ∘ r) (m ∘ r))
    {l m : ℕ → ℕ+} (hl : StrictMono l) (hm : StrictMono m)
    (hpair : ∀ n > 0, T n (fun j => l j.val) (fun j => m j.val)) :
    WinsSecondGame T := by
  let initial : InfiniteSubsequence :=
    ⟨Set.range l, Set.infinite_range_of_injective hl.injective⟩
  refine ⟨tailOffer initial, fun n history => m (indexIn l (history (Fin.last n)).point),
    tailOffer_legal initial, ?_⟩
  intro replies hreplies
  let selected : ℕ → ℕ := fun n => indexIn l (replies n).point
  have hselect (n : ℕ) : l (selected n) = (replies n).point :=
    indexIn_spec l (tailOffer_subset initial hreplies n (hreplies n).2)
  have hpoints := replyPoints_strictMono (tailOffer_legal initial) hreplies
  have hselected : StrictMono selected := by
    intro i j hij
    apply hl.lt_iff_lt.mp
    rw [hselect i, hselect j]
    exact hpoints hij
  change StrictMono (m ∘ selected) ∧
    ∀ n > 0, T n (fun j => (replies j.val).point) (fun j => m (selected j.val))
  refine ⟨hm.comp hselected, fun n hn => ?_⟩
  let limit := selected (n - 1) + 1
  let embed : Fin n ↪o Fin limit := OrderEmbedding.ofStrictMono
    (fun i => ⟨selected i.val, Nat.lt_succ_of_le (hselected.monotone (by omega))⟩)
    (fun _ _ hij => hselected hij)
  have hshort := hereditary (fun j => l j.val) (fun j => m j.val) embed hn
    (hpair limit (Nat.succ_pos _))
  change T n (fun j => l (selected j.val)) (fun j => m (selected j.val)) at hshort
  simpa only [hselect] using hshort

end OMA.RamseyGame

open OMA.S_mo_336896 OMA.RamseyGame

theorem OMA.solution : type_of% @OMA.S_mo_336896.main := by
  intro T _ _ hereditary hfirst
  obtain ⟨choose, hchoose, hwins⟩ := hfirst
  let replies := playAgainst choose
  have hreplies : LegalPlay choose replies := playAgainst_legal choose
  obtain ⟨m, hm, hpair⟩ := hwins replies hreplies
  exact winningFromPair hereditary (replyPoints_strictMono hchoose hreplies) hm hpair
