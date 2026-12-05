import OMAStatements.S_arxiv_1808_06438

open OMA.S_arxiv_1808_06438

private lemma one_step {n : ℕ} {a b : Exponents n} (hab : ∀ l, a l ≤ b l)
    (hs : ∑ l, b l = (∑ l, a l) + 1) {k : Fin n} (hk : a k < b k) :
    ∀ l, b l = a l + (if l = k then 1 else 0) := by
  let c : Exponents n := fun l => a l + (if l = k then 1 else 0)
  have hcb : ∀ l, c l ≤ b l := by
    intro l
    by_cases he : l = k
    · subst l
      simpa [c] using hk
    · simpa [c, he] using hab l
  have hc : ∑ l, c l = ∑ l, b l := by
    rw [hs]
    simp [c, Finset.sum_add_distrib]
  intro l
  change b l = c l
  by_contra h
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun l _ => hcb l)
    ⟨l, Finset.mem_univ _, lt_of_le_of_ne (hcb l) (Ne.symm h)⟩
  omega

private lemma quotient_exchange {n : ℕ} {v w : Exponents n} {rank : Fin n → ℕ}
    (hinj : Function.Injective rank) {j : Fin n}
    (hgt : RevLexGreater rank w v)
    (hbound : ∀ l, w l ≤ v l + (if l = j then 1 else 0))
    (hsum : ∑ l, w l = ∑ l, v l) :
    ∃ k, rank j < rank k ∧ 0 < v k ∧ w = exchange v k j := by
  obtain ⟨k, hk, htop⟩ := hgt
  let b : Exponents n := fun l => v l + (if l = j then 1 else 0)
  have hb : ∑ l, b l = (∑ l, w l) + 1 := by
    rw [hsum]
    simp [b, Finset.sum_add_distrib]
  have he := one_step hbound hb (lt_of_lt_of_le hk (Nat.le_add_right _ _))
  have hkj : k ≠ j := by
    intro h
    subst k
    have h' := he j
    simp at h'
    omega
  have hwj : w j = v j + 1 := by simpa [b, hkj.symm] using (he j).symm
  have hr : rank j < rank k := by
    rcases lt_trichotomy (rank j) (rank k) with h | h | h
    · exact h
    · exact (hkj (hinj h).symm).elim
    · have := htop j h
      omega
  refine ⟨k, hr, by omega, ?_⟩
  funext l
  have hl := he l
  by_cases hlj : l = j <;> by_cases hlk : l = k <;>
    simp [exchange, hlj, hlk] at hl ⊢ <;> omega

private lemma exchange_gt {n : ℕ} {v : Exponents n} {i j : Fin n} (hvi : 0 < v i)
    {rank : Fin n → ℕ} (hji : rank j < rank i) :
    RevLexGreater rank (exchange v i j) v := by
  have hne : i ≠ j := by
    intro h
    subst j
    exact (lt_irrefl _) hji
  refine ⟨i, ?_, ?_⟩
  · simp [exchange, hne]
    omega
  · intro k hk
    have hki : k ≠ i := by
      intro h
      subst k
      exact (lt_irrefl _) hk
    have hkj : k ≠ j := by
      intro h
      subst k
      omega
    simp [exchange, hki, hkj]

private lemma rev_trans {n : ℕ} {rank : Fin n → ℕ} (hinj : Function.Injective rank)
    {a b c : Exponents n} (hab : RevLexGreater rank a b) (hbc : RevLexGreater rank b c) :
    RevLexGreater rank a c := by
  obtain ⟨i, hi, hiTop⟩ := hab
  obtain ⟨j, hj, hjTop⟩ := hbc
  rcases lt_trichotomy (rank i) (rank j) with h | h | h
  · exact ⟨j, (hiTop j h).trans_lt hj, fun k hk => (hiTop k (h.trans hk)).trans (hjTop k hk)⟩
  · have h' := hinj h
    subst j
    exact ⟨i, hi.trans hj, fun k hk => (hiTop k hk).trans (hjTop k hk)⟩
  · exact ⟨i, hi.trans_le (hjTop i h).le, fun k hk => (hiTop k hk).trans (hjTop k (h.trans hk))⟩

/-- The desired donor is last, with all potential recipients later than the other variables. -/
private def exchangeRank {n : ℕ} (u v : Exponents n) (i k : Fin n) : ℕ :=
  (if k = i then 2 * n else if v k < u k then n else 0) + k.val

private lemma exchangeRank_injective {n : ℕ} (u v : Exponents n) (i : Fin n) :
    Function.Injective (exchangeRank u v i) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  unfold exchangeRank at hab
  all_goals repeat' split at hab
  all_goals omega

private lemma exchangeRank_top {n : ℕ} (u v : Exponents n) {i k : Fin n} (hk : k ≠ i) :
    exchangeRank u v i k < exchangeRank u v i i := by
  have hk' := k.isLt
  simp only [exchangeRank, if_true, if_neg hk]
  split <;> omega

private lemma reverse_to_exchange {n d : ℕ} {G : Finset (Exponents n)}
    (hdegree : ∀ u ∈ G, ∑ i, u i = d)
    (hlin : ∀ rank : Fin n → ℕ, Function.Injective rank → LinearQuotients G rank) :
    Polymatroidal G := by
  classical
  intro u₀ hu₀ v hv i hi₀
  -- Choose a closest test vector with the same deficient donor and no new recipients.
  let gap : Exponents n → ℕ := fun x => ∑ l, (x l - v l)
  let candidate : Exponents n → Prop := fun x =>
    x ∈ G ∧ x i < v i ∧ ∀ l, v l < x l → v l < u₀ l
  let C := G.filter candidate
  have hc : C.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hu₀, hi₀, fun _ h => h⟩⟩
  obtain ⟨u, huC, huMin⟩ := C.exists_min_image gap hc
  obtain ⟨hu, hi, hsubset⟩ := (Finset.mem_filter.mp huC).2
  let rank := exchangeRank u v i
  have hinj : Function.Injective rank := exchangeRank_injective u v i
  -- Maximize the reverse lex order in the fiber that only moves among recipients.
  let fiber : Set (Exponents n) := {x | x ∈ G ∧ x i = v i ∧
    ∀ l, if v l < u l then x l ≤ u l else x l = v l}
  have hvF : v ∈ fiber := by
    refine ⟨hv, rfl, fun l => ?_⟩
    split <;> omega
  let : IsStrictOrder (Exponents n) (RevLexGreater rank) :=
    { irrefl := fun _ ⟨_, h, _⟩ => (lt_irrefl _) h
      trans := fun _ _ _ => rev_trans hinj }
  have hf : fiber.Finite := G.finite_toSet.subset (fun _ h => h.1)
  have hwf : WellFounded (Subrel (RevLexGreater rank) (· ∈ fiber)) := hf.wellFoundedOn
  obtain ⟨⟨w, hwF⟩, _, hwMax⟩ := hwf.has_min Set.univ
    (show (Set.univ : Set fiber).Nonempty from ⟨⟨v, hvF⟩, Set.mem_univ _⟩)
  obtain ⟨hwG, hwi, hwcoords⟩ := hwF
  have huw : RevLexGreater rank u w := by
    refine ⟨i, by omega, ?_⟩
    intro l hl
    by_cases he : l = i
    · subst l
      exact (lt_irrefl _ hl).elim
    · exact (not_lt_of_ge (exchangeRank_top u v he).le hl).elim
  obtain ⟨j, hj, x, hx, hxgt, hxbound⟩ := hlin rank hinj u hu w hwG huw
  have hjB : v j < u j := by
    by_contra! hj'
    have he := hwcoords j
    simp [not_lt.mpr hj'] at he
    omega
  have hji : j ≠ i := by
    intro he
    subst j
    omega
  obtain ⟨k, hkRank, hkPos, hxEq⟩ :=
    quotient_exchange hinj hxgt hxbound ((hdegree x hx).trans (hdegree w hwG).symm)
  have hk : k = i := by
    by_contra hki
    have hkB : v k < u k := by
      by_contra! hkn
      have hjVal := j.isLt
      have hkVal := k.isLt
      simp [rank, exchangeRank, hji, hki, hjB, not_lt.mpr hkn] at hkRank
      omega
    have hkj : k ≠ j := by
      intro he
      subst k
      exact (lt_irrefl _) hkRank
    have hxF : x ∈ fiber := by
      refine ⟨hx, ?_, ?_⟩
      · simp [hxEq, exchange, Ne.symm hki, hji.symm, hwi]
      · intro l
        have hwL := hwcoords l
        rw [hxEq]
        by_cases hl : v l < u l
        · simp only [if_pos hl] at hwL ⊢
          by_cases hej : l = j
          · subst l
            simp [exchange, hkj.symm]
            omega
          · simp [exchange, hej]
            omega
        · have hlj : l ≠ j := by
            intro he
            subst l
            exact hl hjB
          have hlk : l ≠ k := by
            intro he
            subst l
            exact hl hkB
          simpa [hl, exchange, hlj, hlk] using hwL
    exact hwMax ⟨x, hxF⟩ (Set.mem_univ _) hxgt
  subst k
  have hxi : x i = v i - 1 := by simp [hxEq, exchange, hji.symm, hwi]
  have hcap : ∀ l, x l - v l ≤ u l - v l := by
    intro l
    have hwL := hwcoords l
    by_cases hl : v l < u l
    · simp only [if_pos hl] at hwL
      by_cases he : l = j
      · subst l
        simp [hxEq, exchange, hji]
        omega
      · simp [hxEq, exchange, he]
        omega
    · simp only [if_neg hl] at hwL
      have hlj : l ≠ j := by
        intro he
        subst l
        exact hl hjB
      simp [hxEq, exchange, hlj, hwL]
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hx, hx, by omega, fun l hl =>
    hsubset l (by have := hcap l; omega)⟩
  have hgap : ∀ l, x l - v l = u l - v l := by
    intro l
    refine le_antisymm (hcap l) ?_
    by_contra! h
    have hs : gap x < gap u := Finset.sum_lt_sum (fun a _ => hcap a)
      ⟨l, Finset.mem_univ _, h⟩
    exact (not_lt_of_ge (huMin x hxC)) hs
  let a : Exponents n := fun l => v l - (if l = i then 1 else 0)
  have hab : ∀ l, a l ≤ x l := by
    intro l
    by_cases he : l = i
    · subst l
      simp [a, hxi]
    · by_cases hl : v l < u l
      · have := hgap l
        simp [a, he]
        omega
      · have hlj : l ≠ j := by
          intro h
          subst l
          exact hl hjB
        have hwL := hwcoords l
        simp [hl] at hwL
        simp [a, hxEq, exchange, he, hlj, hwL]
  have haPlus : ∀ l, a l + (if l = i then 1 else 0) = v l := by
    intro l
    by_cases he : l = i
    · subst l
      simp [a]
      omega
    · simp [a, he]
  have hsPlus : (∑ l, a l) + 1 = ∑ l, v l := by
    rw [← show ∑ l : Fin n, (if l = i then (1 : ℕ) else 0) = 1 by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => haPlus l)
  have hs : ∑ l, x l = (∑ l, a l) + 1 := by rw [hsPlus, hdegree x hx, hdegree v hv]
  have hjPlus : a j < x j := by
    have := hgap j
    simp [a, hji]
    omega
  have hxe : x = exchange v i j := funext (one_step hab hs hjPlus)
  exact ⟨j, hsubset j hjB, hxe ▸ hx⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06438.main := by
  intro n d G hdegree
  constructor
  · intro hex rank hinj u hu v hv huv
    obtain ⟨i, hi, htop⟩ := huv
    obtain ⟨j, hj, hm⟩ := hex u hu v hv i hi
    have hij : i ≠ j := by
      intro h
      subst j
      omega
    have hjlt : rank j < rank i := by
      rcases lt_trichotomy (rank j) (rank i) with h | h | h
      · exact h
      · exact (hij (hinj h).symm).elim
      · have he := htop j h
        omega
    refine ⟨j, hj, exchange v i j, hm, exchange_gt (by omega) hjlt, ?_⟩
    intro k
    dsimp [exchange]
    omega
  · exact reverse_to_exchange hdegree
