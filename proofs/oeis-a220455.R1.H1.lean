import OMAReductions.R_oeis_a220455_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((7 < n) ∧ (n ≤ 1007))) || decide (0 < ((e % 226 : ℕ)) ∧ 0 < (n - ((e % 226 : ℕ))) ∧ ((e % 226 : ℕ)) + (n - ((e % 226 : ℕ))) = n ∧ (3 * ((e % 226 : ℕ)) - 2).Prime ∧ (3 * ((e % 226 : ℕ)) + 2).Prime ∧ (2 * ((e % 226 : ℕ)) * (n - ((e % 226 : ℕ))) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 226 900 154671848036984332766618539745663483192172035211518091846173064320139682155527157334227954415000034126884501262357491113695203785727722483299927999255476001558535287172342439598001721637924026173887365283323360076856262116234416442351013525277105627022485611555357668121655248603536079724173971422110066384201521597154480020249965771684331632585768357629555193725662259830513132509760925388885047827329287156682666374662574561231367127278867262216705403572533887386656714797757515691989859047355331079622595903552966413025788714666312154254931312881782336509051785768277836798153631766229631352780398700282819864247566728023272023038443301613873819644311190867048765874362150693761005976364938636850324072310228320883860870553258304982086334333475576722928288915439053172075862254470163271836066180716853509333010492960037166153093246603979142401978627335718102733529644742202259033257642405148531415900589789333399638053110390775142435292757774915610566662657081908248434458578867839649236686201723879407281027526779761780753804732166630887266100705838178521464084751924287529251597882907760488490956994344020765349541868814457659705537429577576714186350979150230864288850412358000125281438933721440763031403148496930426657988040681471047101794729923040280503822053299781736580126280348670065215135165534039450546005189602239194091999451779094530763382683416696464858772349731538809083158244051534827175506818200392977014175682896682316304269998479266227909893689347245430220034357458382132783907327554393798302029593610322454512142647713457831879003481146670769425764651432441340402431557476998862884987313369609596916668286981091910849502670887918209071942917170839366490871956223240447251820902761991985754139241747329381700744188605345306465151227455145207452929163110218552322268265744007136850143233591786191209272672247646371067355467630099240005111209952531345204281748274922400521242960443982591137775502263500471443457773115794393440600254630126222181025547963056563021137566452559724089526991800830794272844595414583475777007617098229719936415939707743148068600029039147581838575235736697760618445142823885 8 = true ∧ goW P 226 100 1715917226134313569403564401497891371755816396594695119893067526113705826659594913997508959358288842747195444916300483856954610569019194683339274082724505471427445000061294596159462056597191952630018459960682672367350023676350238711389 908 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a220455_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 908
    · have := goWS _ _ _ _ _ hgo.1 (n - 8) (by omega)
      rwa [show 8 + (n - 8) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 908) (by omega)
      rwa [show 908 + (n - 908) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
