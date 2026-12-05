import OMAReductions.R_oeis_a227898_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((5 < n) ∧ (n ≤ 906))) || decide (((e % 354 : ℕ)).Prime ∧ ((e % 354 : ℕ)) < n ∧ (((e % 354 : ℕ)) + 6).Prime ∧ (n + (n - ((e % 354 : ℕ))) ^ 2).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 354 900 14717128434514459424051358351659318225035946590297094019414243121542591702456256691491542974741783863598769020511123210955723617111099846001580822204599434101136376527760625685980910045681036578035417020089021707470496282283879630006134216149203936744134650879057388421777403106358796561245842505839843249422849639724331789835416404222081105506933891064471711183678550093447017763223650966843532430671447817910948660167420447281276440069468246077539862899137261513790886279830774724789571668434590898497668619155784134509967742306907472083762155779281971826310070005654998198627265559385357725769391017190690904526712601980911536764991854627346392485436668724378375719045727346733733696383822412516005099685804586670239544753912799992677219655031559965904963746620064930928456312600909633621788376669568430379148766236583437847253863701854550127056065595498523452682682667300782329994400645422728721377325305604311001543661218139065630180176910599057521808388453790772899818420702870161532899663049247659296253411753783107885221076973128008948548173157399449622606007430814917786986859126267437117513026476557270227902516271020054932928569809993892058022929811671377511654587776673795211340861904750784110320387877304735488886562390668395227016083800755596149332431863810145539434682899627149276322638960421797451696077207356996025232894182806639187061484863434275542304553243614977893680359152020990816362472414713112930175000939088655014177274233264167066713504788643829199300069684712065573514065622734874602214673514524210154971447986333772364892341625970566641581684404068399107768662353803837550715644094734069888008852694819423046574350781726264648860165711371531248658272039475677397892474393737236253829654776661683704167550203648658582658935809509953565809295512632675811023905921837143816141167668946270489244483711957263062274115828476610646803520382687028395995309062673708352796975121664187622458006957714138214056171496519981943161674042011888547008691764644547643961562196194966858107021265857321943105063755514677737043793030252189276904777786098494558510756978635012246101411169934380427856599815083166816026135606872596089284027595567217080487914764023913154661158031067856447524516289387242068473372542052061900633720043699963523170330505236908732876268672062236232599685387 6 = true ∧ goW P 354 1 17 906 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a227898_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 906
    · have := goWS _ _ _ _ _ hgo.1 (n - 6) (by omega)
      rwa [show 6 + (n - 6) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 906) (by omega)
      rwa [show 906 + (n - 906) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, he⟩
