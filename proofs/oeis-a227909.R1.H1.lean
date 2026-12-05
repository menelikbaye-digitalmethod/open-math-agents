import OMAReductions.R_oeis_a227909_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((1 < n) ∧ (n ≤ 1001))) || decide (((e % 558 : ℕ)) + (2 * n - ((e % 558 : ℕ))) = 2 * n ∧ Nat.Prime ((e % 558 : ℕ)) ∧ Nat.Prime (2 * n - ((e % 558 : ℕ))) ∧ Nat.Prime ((((e % 558 : ℕ)) - 1) * ((2 * n - ((e % 558 : ℕ))) + 1) - 1))

set_option maxRecDepth 100000 in
theorem hgo : goW P 558 900 132506715561274132185300971270290900623842760636925060708687918801261064492601266477530303621505784081051625083336256527841583971343471933538963426875406392330037688519473154912702882748327346418141930471326481489670399359553484067702670859791370299178565105601278220599208710979086035566253632124336666355549287027937780037554239415539488620494453717675952430575106496092985711834512043596186404911533751545939830654311097251532996709386586183211842238561818667582812345964182505712128091995963166977847454921484470392298080737213861405191098305418873609297313318198948267972233440214294928266642836639365290475539403873078277333180920830126806431055522865054479903072659041637402140180084244517509887436277788617770015223350764710140640174928406649409865166616435389670281377156414647165120698778413310606074935303781174621334408262064882127968576099854480317785432665972858262213858274484495541440441804722535632040094918440446079011847119623664421015910928786645220732409421879808471131967722231956729133467415601673853447902367136144498931787534971457420285006944987087874261707369633328053364026030246207927598262932543828803765761900616869816906276301075011404481850175773049834856526240110142321364754211691757744401705647335524830823619804384530820879198992741775659118933242334688143018069310923008258561049158326120589900952069178911927660409511151123120183208134549758833595361076284048725236203487243325960998795184209370618482072465469571015127198039639970708122531142576572888452582496939514668451066103188650279677604160707459162101740311441150118659682693182385295033159688332992118217577975362751700550633341829387965743556347424301647301237587057675909515105749652899690061146325913372507856425542898803960441043285192781384721547139989524443076543993867465747176355674769321992609269754967310070358768305837862977584550204180860139401459410738208108777049830810796381025082595729346348683285462034357440794638396241204847101848401404122243082646559964187711279025648693231422411576591634201268213147871484691217743911139508408930838206410223541023228182443485252921265624848652944400771702432312706414983641871707432782317443892379727577173755531247533330361793479288137234825572577680697680209943440677959178566017660171896047376761581335797334944918557118744284712915967131155444156978001471822216786442328434195233614412574088075296450314703535414826218508785233128612889587816421640786273040598608187417912862704276104247952652749728807648245334560 2 = true ∧ goW P 558 100 4385788485863383244219365823172222498568113437436065905364465694746223085075517965622778603132150312820250111600978392336547532160152458442708095468734245572925306758950937328204156571588701817996585263277931196910137115790840247864577183988199045955926102843030314975199731 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a227909_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 902
    · have := goWS _ _ _ _ _ hgo.1 (n - 2) (by omega)
      rwa [show 2 + (n - 2) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 902) (by omega)
      rwa [show 902 + (n - 902) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
