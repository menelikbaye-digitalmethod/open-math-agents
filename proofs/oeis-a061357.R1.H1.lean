import OMAReductions.R_oeis_a061357_R1

namespace OMA.Auto

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pr_iff x)

def goW (P : ℕ → ℕ → Bool) (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => P n (N % B) && goW P B c (N / B) (n + 1)

theorem goWS (P : ℕ → ℕ → Bool) (B : ℕ) : ∀ c N n, goW P B c N n = true → ∀ i < c, ∃ e, P (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [goW, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def P (n e : ℕ) : Bool := decide (¬ ((4 ≤ n) ∧ (n ≤ 1003))) || decide (0 < ((e % 94 : ℕ)) ∧ ((e % 94 : ℕ)) < n ∧ (n - ((e % 94 : ℕ))).Prime ∧ (n + ((e % 94 : ℕ))).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 94 900 114086159681522202866525496936296462700475564199287730984563166528418716849131016021163527423907281970177936812103086046416048972396661196337634736821992889171977337562010599711570065780410518370816638331897724300453478477873585816646830568020787404185074269426624485992875544203005588201708967965774073905121467444037003972721635044721708107033194353171807665659913598419351420188679765737972112592060778487036768396200682801584339791257890742255543966333283613436472339519878742820878862772596093505551080638004766767289452959859120210501965026523712875887604665917868402501303992469440873355137460399812075501930868859477626429803846439368207217746411869033902817761707960112825657885386227294535452540862055004994326017657904806223663894188236103629487500689245465549589200326996806968832063527768181395933193869546241618714978071473094324887992773066985633085290340447607729450792402724953809672314136858004509005207925301203434221437313637385874512607019062372233214417451082916883953973958982327782223809733602554707126983550839244252298782453781391183495837792313427321183300909175481031955257994770766908555596651730959527158475321896769296100571704057941084491772083885383421757101149353252819952918689721769607715004382421432816815723204796041154466851049005617309945240940348683442411859178466780429516495055293363469517439243501130238802205486271183914347106629630539213688206399921904813711110658666467393273493130631382717256268619683386026894690908277510203765928010212636872685853216305876156945598321847914667454533930484154208224493227251530780532107624187093530768770104947660714466806282689547516913640038059990014096668675008997124785990253929695138493190839838497316770050816239459305886816576440923193422730231620192386892436792208094575949558078882769 4 = true ∧ goW P 94 100 13376512308416539327003995237413951122453793007880579059172380329266997357975668188501121085389296379238099318300057876842053778916036371699235407301971358834894489337687653668465345203677663245033 904 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a061357_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 904
    · have := goWS _ _ _ _ _ hgo.1 (n - 4) (by omega)
      rwa [show 4 + (n - 4) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 904) (by omega)
      rwa [show 904 + (n - 904) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, he⟩
