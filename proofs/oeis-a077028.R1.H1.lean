import OMAReductions.R_oeis_a077028_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((n ≠ 0) ∧ (n ≠ 1) ∧ (n ≠ 6) ∧ (n ≠ 30) ∧ (n ≠ 54) ∧ (n ≤ 999))) || decide (((e % 73 : ℕ)) ≤ n ∧ Nat.Prime (((e % 73 : ℕ)) * (n - ((e % 73 : ℕ))) + 1))

set_option maxRecDepth 100000 in
theorem hgo : goW P 73 900 41690163037780864485379513686234658283472185243786098918737509313572000015233143112214971723235914884198558020110441304121948269896213682225017068466444589507297619185755127707439953585025182692511783760522772625012427613958003398912191344397198973732135747042199374754317418361092737101273302165787222024387104569125933972495414480837147035362087555909511810536040421613323190580162858916323603933086407751493038405269489238446382215733172339668722691298025594667371484023939710334452036918665470334873024984988055390774104027192144449466878118722070853014134354806895929429491758507320119826008701895229145386966913267764823300445805359933665986166819607149030878366323649817087258917196556920533612997294559847852391812953077797019309915500881237505993532996666072794964428715677283560443142594038800996048553236722694094426072305804784777242045347197812297563911145120283656420451142468860779733151602801213931984819206969564024578062439662957785694241280607076847993255584970585942846283871000461669162289793655047474532926035013903640026885194951555288026401074131888207460462863662653854160872202701554365488407861415373356119714761344267395761388901543192031240287821756663849337681654265714832733098542990264489509609996331220201473615828869886127040846872049618655427842924879864907024343984194749704283672331148847609300018630378302643600119012607286641415819938537462966289613563960979003556871122880060927653721974218123810595388039513183480074261196632538405885228491794077557285448686822755925223983767789313920563963163762756044289013827735073358545265327821428296246436261946262981264701635937950768950231242915174548527996091761224191680594030680786033591628 0 = true ∧ goW P 73 100 530768072586775681985759601161744760535587738036398980261093373334048860340940410917809378714123324143684891593716441735141950917380702618509215476017608201879571130429505187920254076434 900 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a077028_R1.H1 := by
  intro n h0_ h1_ h2_ h3_ h4_ h5_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 900
    · have := goWS _ _ _ _ _ hgo.1 (n - 0) (by omega)
      rwa [show 0 + (n - 0) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 900) (by omega)
      rwa [show 900 + (n - 900) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_, h3_, h4_, h5_⟩ he
  · exact ⟨_, he⟩
