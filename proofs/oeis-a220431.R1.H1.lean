import OMAReductions.R_oeis_a220431_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((3 < n) ∧ (n ≤ 1003))) || decide (0 < ((e % 351 : ℕ)) ∧ 0 < (n - ((e % 351 : ℕ))) ∧ ((e % 351 : ℕ)) + (n - ((e % 351 : ℕ))) = n ∧ (3 * ((e % 351 : ℕ)) - 1).Prime ∧ (3 * ((e % 351 : ℕ)) + 1).Prime ∧ (((e % 351 : ℕ)) * (n - ((e % 351 : ℕ))) - 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 351 900 384212971870304839278833602433219313459464018539763797283626360738217541303585636086016375331031088713270191511439526876270894145642715904553921703848101448992161464843695787582644054676394913702372591042312426561698042898508701375532538473002177417563847092489868767275794866005138716603726753905489263762376637356636332352856520242624717179753086712777225892360456802908030697189749021518861318008541960608336672746677626652339213499919018007037396250642091872310220477155543421591007175996061761272925991395344685078379172638361209232332627608550648677328119229915745769587048610793960539647380944764887543278454587741946377131707755988485338818285462140333613850235389752662568794130353466583789311674417074115782660132713597858624114838779136075316788092154912876026812448819437306885962955723293252633562362767047658818347251757914963616911273902966296484178541247490238994876910273487532609747644874169996369376738429838357271932353034931095880907202926433384324131989241036059237603794375794096915075179022548956042210839671691942776818773329464309862382541708218776145583802874128179357472074400243365664234957609395338654519557204435427369499569081791312641475245283105116242106276198378471417541496219377112653973685601653666172915526704480167415072313212272103807683669061492509804696758504866466407349454575957101522725041372493205582269768395340756822203759881121765770860739683012402652096505889818247494760376365059039570162646855103609786300751763555952676978372807248933536570964250678725467553465442794709093996902257889774702905679400352802815064131381647482967327934897486513377044495929284822932578570740181926159688919062316039389372392297548496977956033584607753304687933624082622580364916290157563255672653298569955422157249092084089816795950409707717185851806783264463716885959159981255569339842844091974358356266469178418892083053828047748590821665361674243986269154772921120776867709480454007995083849669855754341679499404094599251065109442798926295338566531359892613384009572018792747030452808610521753969653283860965551879863046989015129101025070865558459370429556951371339456294754204482543475769475615187225022212412778488129470909532650751027030613178489050546489600121992838528384018988624957853798915734180272137068445899779299514048564799395683583768380 4 = true ∧ goW P 351 100 5807232995453247042695098781739276033934158061286268768583251723452998228902079331942019231751134877927682277957067550720405904866885650471753870709194758491479600525454984264845700940938143558273661018175076573180025032791127048715335846594694641618650 904 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a220431_R1.H1 := by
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
  · exact ⟨_, _, he⟩
